@echo off
setlocal
cd /d "%~dp0"
call leancheck.bat -c %1.c -o %1.olean %1.lean
if errorlevel 1 exit /b 1
leanc -O3 -shared -o %1.dll %1.c
exit /b %ERRORLEVEL%
