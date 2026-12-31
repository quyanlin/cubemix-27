"""Find the compiler and linker flags for the optional GMP checks."""
import shutil
import shlex
import subprocess


def gmp_flags(name):
    if shutil.which("pkg-config"):
        p = subprocess.run(["pkg-config", "--cflags", "--libs", name],
                           text=True, capture_output=True)
        if p.returncode == 0:
            return shlex.split(p.stdout)
    return ["-lgmpxx", "-lgmp"] if name == "gmpxx" else ["-lgmp"]
