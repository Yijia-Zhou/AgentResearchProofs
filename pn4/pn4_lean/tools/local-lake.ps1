$deps = Get-ChildItem -Directory '[local path]'
$env:GIT_CONFIG_COUNT = [string]$deps.Count
for ($i=0; $i -lt $deps.Count; $i++) {
  [Environment]::SetEnvironmentVariable("GIT_CONFIG_KEY_$i", 'safe.directory')
  [Environment]::SetEnvironmentVariable("GIT_CONFIG_VALUE_$i", $deps[$i].FullName.Replace('\','/'))
}
& '[local path]' @args
exit $LASTEXITCODE
