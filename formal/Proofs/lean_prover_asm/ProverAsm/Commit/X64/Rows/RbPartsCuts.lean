module

public import ProverAsm.Commit.X64.Rows.RbPlacesCuts
public import ProverAsm.Commit.X64.Rows.PartsCuts

/-!
# `additive_ntt_f64::rows`, tag 2: the cuts of the output and the parts (1815 to 2024)

The code is that of tag 1's second part at other directives and with other registers (`PartsCuts`). R15 has the positions left,
R13 the words of a run, and the code spills the part's address and the positions before the run at other offsets. The ghosts are
those of `PartsCuts`, with 70 to 73 as in `RbPlacesCuts`.
-/

namespace ProverAsm.Commit.X64.Rows.Tag2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the second part, each with its target. -/
def jtQ : List (Nat × Nat) :=
  [(1825, 1831), (1830, 2340), (1834, 1841), (1840, 2390), (1845, 1967), (1848, 1972), (1852, 2267), (1857, 2270),
    (1862, 1994), (1876, 1999), (1883, 1910), (1909, 1958), (1913, 1933), (1923, 1930), (1926, 1918), (1928, 1933),
    (1932, 2242), (1937, 2245), (1940, 2231), (1942, 2231), (1946, 1891), (1957, 1885), (1966, 2005), (1971, 2003),
    (1983, 1849), (1986, 1978), (1993, 1863), (1998, 2340), (2393, 1827)]

def cutsQ : List Nat :=
  [1827, 1841, 2267, 2270, 2245, 2231, 2242, 1967, 1994, 1839, 1978, 1849, 1861, 1992, 1863, 1910, 1918, 1933, 1957,
    1891, 2005, 2024]

/-- A cut of the second part. A read region or a born one may follow the seven. -/
def mk (i ret : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (al : List (Sym × Nat × Int)) (born : List Nat) : Cut2 where
  i := i
  rs := rs1 ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ capW ++ words
  dirty := [(0, 0, 608)]
  born := born
  labels := labs
  ro := if born == [] then (if rs == [] then [2, 3, 4, 5, 6] else [2, 3, 4, 5, 6, 7]) else [2, 3, 4, 5, 6]
  aliases := (.ptr 0 616, 6, 0) :: al
  ret := ret

/-- The slots of the places, of the output's number of words, and of its address. -/
def outW : List Write := [⟨0, 16, 8, .var 24⟩, ⟨0, 72, 8, .var 38⟩, ⟨0, 80, 8, .var 40⟩]

/-- Those, and the vector of the parts: its capacity, its block, its length. -/
def partsW : List Write := outW ++ [⟨0, 152, 8, .var 42⟩, ⟨0, 160, 8, .var 41⟩, ⟨0, 168, 8, .var 49⟩]

/-- The first of the calls that end at `handle_error`, with the error's first word in RDI (ghost 58). -/
def erD : Cut2 := { er 1827 1830 with regs := [(.rsp, .ptr 0 8), (.rdi, .var 58)] }

def qd : Cut2 := { pd with ret := 1839 }

def om : Cut2 := mk 1839 0 []
  [(.rbp, .var 21), (.r14, .var 9), (.r13, .var 24), (.rax, .var 40)] [⟨0, 72, 8, .var 38⟩] [] []

def ou : Cut2 := mk 1841 0 [(32, 8)]
  [(.rbp, .var 21), (.r14, .var 9), (.r13, .var 24), (.rax, .var 40)]
  [⟨0, 72, 8, .var 38⟩] [(.var 9, 7, 0)] []

def f1 : Cut2 := mk 1978 1992 [(32, 8)]
  [(.rbp, .var 21), (.r14, .var 9), (.r13, .var 24), (.r15, .lit 0), (.rsi, .var 26), (.r12, .var 28),
    (.rax, .var 43)] outW [(.bin .add .W64 (.var 9) (.bin .mul .W64 (.var 28) (.lit 8)), 7, 0)] []

def f2 : Cut2 := mk 1849 1861 []
  [(.rbp, .var 21), (.r14, .var 9), (.r13, .var 24), (.r12, .var 28)] outW [] []

/-- The registers after the `malloc` of the parts. -/
def pvR : List (Reg64 × Sym) :=
  [(.rbp, .var 21), (.r14, .var 9), (.r13, .var 24), (.r12, .var 28), (.r15, .var 44), (.rbx, .var 45), (.rax, .var 41)]

def pv (i : Nat) : Cut2 := mk i 0 [] pvR outW [] []

def fs : Cut2 := mk 1863 0 [(33, 48)] pvR outW [(.var 41, 7, 0)] [7]

/-- The registers in the loop over the runs. -/
def runR : List (Reg64 × Sym) :=
  [(.rdi, .var 41), (.rbp, .var 46), (.r15, .var 44), (.r12, .var 28), (.r10, .var 47), (.r9, .var 48)]

def hd : Cut2 := mk 1910 0 [(32, 8)] runR (partsW ++ cntW) [(.var 46, 7, 0)] []

def inr : Cut2 := mk 1918 0 [(32, 8)] (runR ++ [(.rax, .var 53), (.rcx, .var 43), (.rbx, .var 50)]) (partsW ++ cntW)
  [(.bin .add .W64 (.var 46) (.bin .mul .W64 (.var 50) (.lit 8)), 7, 0)] []

def tl : Cut2 := mk 1933 1957 [] (runR ++ [(.rbx, .var 50)]) (partsW ++ cntW) [] []

/-- The registers at a part's end, kept by the call that grows the block. -/
def pushR : List (Reg64 × Sym) :=
  [(.rbp, .var 46), (.r15, .var 44), (.r14, .var 51), (.r13, .var 52), (.rbx, .var 50)]

def rsv : Cut2 := mk 1957 0 [] (pushR ++ [(.r12, .var 48)])
  (partsW ++ cntW ++ [⟨0, 40, 8, .var 47⟩, ⟨0, 48, 8, .var 28⟩]) [] []

def psh : Cut2 := mk 1891 0 [(33, 48)]
  (pushR ++ [(.rdi, .var 41), (.rsi, .var 49), (.r10, .var 47), (.r9, .var 48), (.r12, .var 28)]) partsW
  [(.bin .add .W64 (.var 41) (.bin .shl .W64 (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4)),
    7, 0)] [7]

/-- The registers after the parts. -/
def dnR : List (Reg64 × Sym) :=
  [(.rbp, .var 55), (.r12, .var 49), (.r13, .var 24), (.r14, .var 73), (.r15, .var 70), (.rbx, .var 54)]

def dn : Cut2 := mk 2005 0 [] (dnR ++ [(.rdi, .var 41)]) outW [] []

/-- The words of the job, by region offset: `rows`' captures (496), the word with their address (144), the view of the
parts (152), the closure's environment (248), and the word with its address (96). -/
def jobW : List Write :=
  [⟨0, 496, 8, .ptr 0 104⟩, ⟨0, 504, 8, .ptr 0 240⟩, ⟨0, 512, 8, .ptr 0 376⟩, ⟨0, 144, 8, .ptr 0 496⟩, ⟨0, 32, 8, .var 41⟩,
    ⟨0, 152, 8, .var 41⟩, ⟨0, 160, 8, .lit 1⟩, ⟨0, 168, 8, .var 49⟩, ⟨0, 248, 8, .ptr 0 144⟩, ⟨0, 256, 8, .ptr 0 152⟩,
    ⟨0, 96, 8, .ptr 0 248⟩]

/-- Before the dispatch. -/
def dq : Cut2 := mk 2024 0 [] dnR (outW ++ jobW) [] []

end

end ProverAsm.Commit.X64.Rows.Tag2
