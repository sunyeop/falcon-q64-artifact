# Old and new values of the quoted numbers

| Quantity | campaign_20261207c (f242c63) | campaign_20261209 (8a18779) |
|---|---|---|
| T1 Portable expand 512 braga (µs) | 206.30 | 208.70 |
| T1 Portable expand 512 pornin (µs) | 165.60 | 168.20 |
| T1 Portable expand 512 ours (µs) | 78.60 | 79.90 |
| T1 Portable expand 512 speedup vs faster baseline | 2.11x / 52.54% (vs pornin) | 2.11x / 52.50% (vs pornin) |
| T1 Portable expand 512 reduction vs Pornin | 52.54% | 52.50% |
| T1 Portable expand 1024 braga (µs) | 446.50 | 454.20 |
| T1 Portable expand 1024 pornin (µs) | 354.80 | 357.30 |
| T1 Portable expand 1024 ours (µs) | 164.10 | 166.80 |
| T1 Portable expand 1024 speedup vs faster baseline | 2.16x / 53.75% (vs pornin) | 2.14x / 53.32% (vs pornin) |
| T1 Portable expand 1024 reduction vs Pornin | 53.75% | 53.32% |
| T1 Portable sign 512 braga (µs) | 300.50 | 305.20 |
| T1 Portable sign 512 pornin (µs) | 312.40 | 316.70 |
| T1 Portable sign 512 ours (µs) | 166.90 | 169.10 |
| T1 Portable sign 512 speedup vs faster baseline | 1.80x / 44.46% (vs braga) | 1.80x / 44.59% (vs braga) |
| T1 Portable sign 512 reduction vs Pornin | 46.57% | 46.61% |
| T1 Portable sign 1024 braga (µs) | 627.40 | 639.50 |
| T1 Portable sign 1024 pornin (µs) | 642.30 | 652.90 |
| T1 Portable sign 1024 ours (µs) | 358.20 | 361.20 |
| T1 Portable sign 1024 speedup vs faster baseline | 1.75x / 42.91% (vs braga) | 1.77x / 43.52% (vs braga) |
| T1 Portable sign 1024 reduction vs Pornin | 44.23% | 44.68% |
| H control Portable sign 512 (µs) | 180.80 | 182.70 |
| H control Portable sign 1024 (µs) | 386.90 | 393.60 |
| T1 AVX2 expand 512 braga (µs) | 185.20 | 188.90 |
| T1 AVX2 expand 512 pornin (µs) | 102.40 | 104.50 |
| T1 AVX2 expand 512 ours (µs) | 55.85 | 57.10 |
| T1 AVX2 expand 512 speedup vs faster baseline | 1.83x / 45.46% (vs pornin) | 1.83x / 45.36% (vs pornin) |
| T1 AVX2 expand 512 reduction vs Pornin | 45.46% | 45.36% |
| T1 AVX2 expand 1024 braga (µs) | 401.50 | 410.10 |
| T1 AVX2 expand 1024 pornin (µs) | 216.30 | 220.90 |
| T1 AVX2 expand 1024 ours (µs) | 116.30 | 119.00 |
| T1 AVX2 expand 1024 speedup vs faster baseline | 1.86x / 46.23% (vs pornin) | 1.86x / 46.13% (vs pornin) |
| T1 AVX2 expand 1024 reduction vs Pornin | 46.23% | 46.13% |
| T1 AVX2 sign 512 braga (µs) | 266.50 | 269.70 |
| T1 AVX2 sign 512 pornin (µs) | 248.40 | 251.30 |
| T1 AVX2 sign 512 ours (µs) | 103.20 | 105.10 |
| T1 AVX2 sign 512 speedup vs faster baseline | 2.41x / 58.45% (vs pornin) | 2.39x / 58.18% (vs pornin) |
| T1 AVX2 sign 512 reduction vs Pornin | 58.45% | 58.18% |
| T1 AVX2 sign 1024 braga (µs) | 559.60 | 565.50 |
| T1 AVX2 sign 1024 pornin (µs) | 507.50 | 514.40 |
| T1 AVX2 sign 1024 ours (µs) | 220.90 | 222.10 |
| T1 AVX2 sign 1024 speedup vs faster baseline | 2.30x / 56.47% (vs pornin) | 2.32x / 56.82% (vs pornin) |
| T1 AVX2 sign 1024 reduction vs Pornin | 56.47% | 56.82% |
| H control AVX2 sign 512 (µs) | 114.30 | 116.10 |
| decoder control AVX2 sign 512 (µs) | 111.10 | 113.10 |
| H control AVX2 sign 1024 (µs) | 246.30 | 247.70 |
| decoder control AVX2 sign 1024 (µs) | 234.90 | 238.00 |
| split Portable 512: P/H/O µs; leaf, other, total pp | 312.40/180.80/166.90; 42.13, 4.45, 46.57 | 316.70/182.70/169.10; 42.31, 4.29, 46.61 |
| split Portable 1024: P/H/O µs; leaf, other, total pp | 642.30/386.90/358.20; 39.76, 4.47, 44.23 | 652.90/393.60/361.20; 39.72, 4.96, 44.68 |
| split AVX2 512: P/H/O µs; leaf, other, total pp | 248.40/114.30/103.20; 53.99, 4.47, 58.45 | 251.30/116.10/105.10; 53.80, 4.38, 58.18 |
| split AVX2 1024: P/H/O µs; leaf, other, total pp | 507.50/246.30/220.90; 51.47, 5.00, 56.47 | 514.40/247.70/222.10; 51.85, 4.98, 56.82 |
| phase Portable sign 512 hybrid: rows (S0/S1/S2/W/S6/S7) | A | U µs | 2.58/6.11/28.17/110.68/40.14/3.79 | 191.46 | 186.60 | 2.56/6.13/26.55/112.28/40.31/3.76 | 191.59 | 187.98 |
| attempts/call Portable 512 hybrid | 1.0002 | 1.0002 |
| phase Portable sign 512 ours: rows (S0/S1/S2/W/S6/S7) | A | U µs | 2.74/6.19/26.52/98.87/40.67/3.56 | 178.55 | 176.82 | 2.72/6.32/26.88/99.92/40.80/3.54 | 180.18 | 174.88 |
| attempts/call Portable 512 ours | 1.0009 | 1.0004 |
| phase Portable sign 1024 hybrid: rows (S0/S1/S2/W/S6/S7) | A | U µs | 2.59/10.78/55.93/237.98/84.92/6.91 | 399.11 | 400.97 | 2.61/10.68/55.85/235.71/84.36/6.85 | 396.07 | 400.25 |
| attempts/call Portable 1024 hybrid | 1.0031 | 1.0031 |
| phase Portable sign 1024 ours: rows (S0/S1/S2/W/S6/S7) | A | U µs | 2.93/11.16/56.01/211.75/84.92/6.33 | 373.11 | 371.19 | 3.01/11.07/56.08/211.84/85.25/10.46 | 377.71 | 368.62 |
| attempts/call Portable 1024 ours | 1.0031 | 1.0021 |
| phase Portable expand 512 pornin: rows (E0/E1/E2/E3) | A | U µs | 4.13/44.10/51.33/74.55 | 174.10 | 178.20 | 4.08/44.16/50.92/74.18 | 173.34 | 171.17 |
| phase Portable expand 512 ours: rows (E0/E1/E2/E3) | A | U µs | 4.59/24.05/32.02/24.75 | 85.41 | 83.73 | 4.59/23.96/32.06/24.80 | 85.42 | 82.26 |
| phase Portable expand 1024 pornin: rows (E0/E1/E2/E3) | A | U µs | 6.05/95.15/108.81/163.81 | 373.83 | 365.54 | 6.08/94.79/107.77/162.68 | 371.32 | 386.84 |
| phase Portable expand 1024 ours: rows (E0/E1/E2/E3) | A | U µs | 6.77/47.40/65.32/51.63 | 171.11 | 180.86 | 6.87/47.68/68.19/52.24 | 174.99 | 171.88 |
| phase AVX2 sign 512 hybrid: rows (S0/S1/S2/W/S6/S7) | A | U µs | 2.46/5.71/6.33/98.60/9.26/2.70 | 125.06 | 123.78 | 2.44/5.75/6.09/98.14/8.90/2.68 | 124.00 | 118.02 |
| attempts/call AVX2 512 hybrid | 1.0002 | 1.0002 |
| phase AVX2 sign 512 ours: rows (S0/S1/S2/W/S6/S7) | A | U µs | 2.56/5.68/6.25/87.73/9.09/2.74 | 114.04 | 108.45 | 2.57/5.80/6.16/86.09/9.03/2.70 | 112.35 | 107.23 |
| attempts/call AVX2 512 ours | 1.0009 | 1.0004 |
| phase AVX2 sign 1024 hybrid: rows (S0/S1/S2/W/S6/S7) | A | U µs | 2.64/10.26/12.41/217.19/18.62/4.82 | 265.94 | 255.94 | 2.45/10.01/12.14/209.84/17.78/4.68 | 256.91 | 255.68 |
| attempts/call AVX2 1024 hybrid | 1.0031 | 1.0031 |
| phase AVX2 sign 1024 ours: rows (S0/S1/S2/W/S6/S7) | A | U µs | 2.82/10.24/12.35/186.52/18.51/4.82 | 235.26 | 229.56 | 2.94/10.36/12.34/187.13/18.47/4.77 | 236.00 | 230.17 |
| attempts/call AVX2 1024 ours | 1.0031 | 1.0021 |
| phase AVX2 expand 512 pornin: rows (E0/E1/E2/E3) | A | U µs | 3.90/10.46/28.83/68.69 | 111.89 | 111.83 | 3.72/10.27/28.22/65.82 | 108.03 | 108.60 |
| phase AVX2 expand 512 ours: rows (E0/E1/E2/E3) | A | U µs | 4.13/10.36/23.21/23.45 | 61.15 | 57.38 | 3.92/9.65/22.79/22.68 | 59.04 | 57.39 |
| phase AVX2 expand 1024 pornin: rows (E0/E1/E2/E3) | A | U µs | 5.57/21.29/58.99/143.00 | 228.85 | 225.45 | 5.43/21.11/58.03/143.03 | 227.59 | 224.12 |
| phase AVX2 expand 1024 ours: rows (E0/E1/E2/E3) | A | U µs | 5.76/19.56/48.57/48.56 | 122.46 | 120.73 | 5.89/20.01/49.61/49.39 | 124.90 | 121.35 |
| H replay Portable: pairs replayed (trace + forced) | 1229824 + 49152 = 1,278,976 | 1229824 + 49152 = 1,278,976 |
| H replay Portable: signatures/attempts/blocks, isigma projections | 1600/1601/19216, 0 | 1600/1601/19216, 0 |
| H replay AVX2: pairs replayed (trace + forced) | 1229824 + 49152 = 1,278,976 | 1229824 + 49152 = 1,278,976 |
| H replay AVX2: signatures/attempts/blocks, isigma projections | 1600/1601/19216, 0 | 1600/1601/19216, 0 |
| full-width Portable pornin 512: full8 slowdown | 12.37% | 12.39% |
| full-width Portable pornin 1024: full8 slowdown | 11.56% | 11.64% |
| full-width Portable braga 512: full8 slowdown | 6.98% | 7.00% |
| full-width Portable braga 1024: full8 slowdown | 6.47% | 6.67% |
| full-width AVX2 pornin 512: full8 slowdown | 14.19% | 13.92% |
| full-width AVX2 pornin 1024: full8 slowdown | 13.78% | 13.60% |
| full-width AVX2 braga 512: full8 slowdown | 8.33% | 8.51% |
| full-width AVX2 braga 1024: full8 slowdown | 7.44% | 7.46% |
| Memcheck: retry-build signatures differing from the normal build | gcc-0-retry 70 of 128, clang-18-auto-retry 70 of 128 | gcc-0-retry 59 of 128, clang-18-auto-retry 59 of 128 |
| Memcheck: classification | passed | passed |
| C=Rust main: Rust transcript | 5628809cb3b7ee7b… | 0ec887f0a2b9d846… |
| C=Rust main: retried inputs 512/1024 | 1/17 | 2/10 |
| C=Rust main: rejected attempts 512+1024 | 1+17 = 18 | 2+10 = 12 |
| C=Rust main: largest attempt index | 1 | 1 |
| C=Rust main: two-byte labels 512+1024 | 0+0 = 0 | 0+0 = 0 |
| C=Rust forced: Rust transcript | 439337f053e9ebc5… | 5faaf38292014f7f… |
| C=Rust forced: retried inputs 512/1024 | 64/64 | 64/64 |
| C=Rust forced: rejected attempts 512+1024 | 16749+10008 = 26,757 | 12598+10417 = 23,015 |
| C=Rust forced: largest attempt index | 963 | 1053 |
| C=Rust forced: two-byte labels 512+1024 | 39+28 = 67 | 33+30 = 63 |
