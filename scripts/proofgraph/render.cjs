// Render DOT (stdin) to SVG (stdout) with the pinned Viz.js, so that no Graphviz is needed.
const { instance } = require("@viz-js/viz");
instance().then(v => process.stdout.write(v.renderString(require("fs").readFileSync(0, "utf8"), { format: "svg" })));
