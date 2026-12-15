# PTX's text

The Lean files, litmus tests and hardware records cite NVIDIA's PTX ISA manual by line: `S:7116–7119` means lines 7116 to 7119 of `ptx-isa-9.4.txt`. That file is the PTX ISA 9.4 documentation page with its markup removed and its line breaks kept, followed, from line 53303, by an addendum that gives the PTX ISA 9.5 text of each cited passage whose meaning changed in 9.5.

NVIDIA's notice permits reproducing the manual only with its written approval, so if `ptx-isa-9.4.txt` is not in this folder, build it from NVIDIA's documentation archive:

```
python3 reference/rebuild.py
```

The script downloads the 9.4 page (CUDA 13.4.1) and the 9.5 page (CUDA 13.5.0) and renders both the same way; `addendum-9.5.txt` holds the addendum's own words, with each passage it quotes given as lines of the rendered 9.5 page. The result has the line numbers the citations use. On December 14, 2026 it gave 53,835 lines, each identical to those of the rendering the citations were made against except line 53287, the 9.4 page's "Last updated" date (September 4, 2026 in the archive, September 13 in the copy we rendered), which nothing cites. The script prints the SHA-256 of what it writes, which on that day was `91faad997d4a14ba0f1117e59307482a78c77050a8f8080136b5371c798a9934` (our rendering's, one line apart, is `fe9e8d4551f887d3d380e5c2a4121103233261a9bcab60a765a649a49e08980d`). Any other hash means NVIDIA has changed an archived page since.
