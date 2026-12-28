export SOURCE_DATE_EPOCH = 1798444800
export FORCE_SOURCE_DATE = 1

.PHONY: pdf check
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build growth.tex
	cp build/growth.pdf paper/growth.pdf

check:
	python3 -B check.py
