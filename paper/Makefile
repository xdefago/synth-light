PAPERS = regular-lights two-colour-impossibility

all: $(addsuffix .pdf,$(PAPERS))

%.pdf: %.tex
	pdflatex -interaction=nonstopmode $<
	pdflatex -interaction=nonstopmode $<

clean:
	rm -f $(addsuffix .aux,$(PAPERS)) $(addsuffix .log,$(PAPERS)) \
	      $(addsuffix .out,$(PAPERS)) $(addsuffix .toc,$(PAPERS))

distclean: clean
	rm -f $(addsuffix .pdf,$(PAPERS))

.PHONY: all clean distclean
