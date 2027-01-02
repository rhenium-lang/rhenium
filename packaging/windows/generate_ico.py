#!/usr/bin/env python3
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Generate multi-resolution Windows .ico from Rhenium's Direction A mark.

Uses the pixel-hinted 16x16 geometry from tools/rhenium-doc/theme/favicon.svg,
the 32x32 PNG from tools/rhenium-doc/theme/favicon-32.png, and Lanczos resamples
of tools/vscode-rhenium/media/icon.png (256x256) for 24, 48, 64, 128, and 256px.
"""

import io
import pathlib
import struct
import sys

from PIL import Image, ImageDraw


def render_16px_pixel_hinted() -> Image.Image:
    """Exact 16x16 pixel-hinted Direction A icon matching theme/favicon.svg."""
    bg = (0x14, 0x18, 0x1E, 0xFF)
    border = (0xEE, 0x4C, 0x2C, 0xFF)
    fg = (0xFF, 0xFF, 0xFF, 0xFF)
    img = Image.new("RGBA", (16, 16), (0, 0, 0, 0))
    px = img.load()

    # Rounded 2px corners (16x16), 1px vermilion border, #14181e interior.
    corners_out = {(0, 0), (1, 0), (0, 1), (14, 0), (15, 0), (15, 1),
                   (0, 14), (0, 15), (1, 15), (15, 14), (14, 15), (15, 15)}
    corner_border = {(1, 1), (14, 1), (1, 14), (14, 14)}
    for y in range(16):
        for x in range(16):
            if (x, y) in corners_out:
                continue
            if x == 0 or x == 15 or y == 0 or y == 15 or (x, y) in corner_border:
                px[x, y] = border
            else:
                px[x, y] = bg

    # 'R' glyph from favicon.svg path:
    # M2 3 H7 V4 H8 V8 H7 V9 H6 V10 H7 V11 H8 V13 H6 V11 H5 V9 H4 V13 H2 Z (hole 4..6, 5..7)
    r_rows = {
        3: range(2, 7),
        4: range(2, 8),
        5: [2, 3, 6, 7],
        6: [2, 3, 6, 7],
        7: range(2, 8),
        8: range(2, 7),
        9: [2, 3, 5],
        10: [2, 3, 5, 6],
        11: [2, 3, 6, 7],
        12: [2, 3, 6, 7],
    }
    for y, xs in r_rows.items():
        for x in xs:
            px[x, y] = fg

    # 'e' glyph from favicon.svg path:
    # M10 5 H13 V6 H14 V10 H11 V11 H14 V13 H10 V12 H9 V6 H10 Z (hole 11..12, 7..8)
    e_rows = {
        5: range(10, 13),
        6: range(9, 14),
        7: [9, 10, 12, 13],
        8: range(9, 14),
        9: range(9, 14),
        10: [9, 10],
        11: range(9, 14),
        12: range(10, 14),
    }
    for y, xs in e_rows.items():
        for x in xs:
            px[x, y] = fg

    return img


def encode_png_bytes(img: Image.Image) -> bytes:
    buf = io.BytesIO()
    img.save(buf, format="PNG", optimize=True)
    return buf.getvalue()


def write_ico(images: list[Image.Image], out_path: pathlib.Path) -> None:
    """Write a standard Vista+ PNG-encoded multi-resolution ICO file."""
    entries = []
    for img in images:
        rgba = img.convert("RGBA")
        w, h = rgba.size
        if w > 256 or h > 256:
            raise ValueError(f"ICO image too large: {w}x{h}")
        data = encode_png_bytes(rgba)
        entries.append((w, h, data))

    header = struct.pack("<HHH", 0, 1, len(entries))
    offset = 6 + 16 * len(entries)
    dir_entries = []
    payloads = []
    for w, h, data in entries:
        bw = 0 if w == 256 else w
        bh = 0 if h == 256 else h
        dir_entries.append(struct.pack("<BBBBHHII", bw, bh, 0, 0, 1, 32, len(data), offset))
        payloads.append(data)
        offset += len(data)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(header + b"".join(dir_entries) + b"".join(payloads))


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parents[2]
    src_256 = repo_root / "tools" / "vscode-rhenium" / "media" / "icon.png"
    src_32 = repo_root / "tools" / "rhenium-doc" / "theme" / "favicon-32.png"
    out_ico = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (
        repo_root / "packaging" / "windows" / "rhenium.ico"
    )

    base_256 = Image.open(src_256).convert("RGBA")
    img_32 = Image.open(src_32).convert("RGBA") if src_32.is_file() else base_256.resize(
        (32, 32), Image.Resampling.LANCZOS
    )

    frames = [
        render_16px_pixel_hinted(),
        base_256.resize((24, 24), Image.Resampling.LANCZOS),
        img_32,
        base_256.resize((48, 48), Image.Resampling.LANCZOS),
        base_256.resize((64, 64), Image.Resampling.LANCZOS),
        base_256.resize((128, 128), Image.Resampling.LANCZOS),
        base_256,
    ]
    write_ico(frames, out_ico)
    print(f"Generated {out_ico} ({out_ico.stat().st_size} bytes, {len(frames)} frames)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
