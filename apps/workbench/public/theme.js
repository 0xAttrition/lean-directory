(function () {
  var ok = function (v) { return v === 'dark' || v === 'light'; };
  var t = new URLSearchParams(location.search).get('theme');
  if (!ok(t)) { try { t = localStorage.getItem('theme'); } catch (e) {} }
  if (!ok(t)) t = 'dark';
  document.documentElement.dataset.theme = t;
})();
