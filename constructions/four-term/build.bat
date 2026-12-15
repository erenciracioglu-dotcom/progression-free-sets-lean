@echo off
rem Run from a Visual Studio x64 developer prompt.
cd /d "%~dp0"
cl /nologo /O2 /std:c++17 /EHsc /openmp %*
exit /b %ERRORLEVEL%
