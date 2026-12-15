@echo off
rem Runs Lean with the Mathlib from the repository root (two levels up).
setlocal
set "HERE=%~dp0"
pushd "%HERE%..\.."
for /f "delims=" %%P in ('lake env printenv LEAN_PATH') do set "LP=%%P"
popd
set "LEAN_PATH=%HERE%;%LP%"
cd /d "%HERE%"
lean %*
exit /b %ERRORLEVEL%
