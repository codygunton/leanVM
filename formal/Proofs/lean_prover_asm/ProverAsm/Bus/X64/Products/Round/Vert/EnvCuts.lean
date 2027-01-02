module

public import ProverAsm.Bus.X64.Products.Round.Vert.Cuts

/-!
# The vertical fold: the environment, its code

| template | directive | from there |
|---|---|---|
| `wide` | 7613 | the challenge is stored eight times, and the first tree's runs are coarsened |
| `one1` | 7629 | the second tree's runs |
| `one2` | 7640 | the third tree's runs |
| `envA` | 7652 | the environment is written; more than 256 folded groups go to the pool |
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Build (staysB)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- Ghosts: 20 to 22 the challenge's limbs, 23 and 24 the first tree's runs. -/
def wide : Cut2 where
  i := 7613
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 160 (.var 23), fw 224 (.var 24), fw 2256 (.var 20), fw 2264 (.var 21), fw 2272 (.var 22)]
  bounds := frameBounds [(1472, 32), (1504, 32), (1536, 32), (1568, 32), (1600, 32), (1632, 32)]
  ret := 7629

/-- Ghosts: 20 to 22 the last `Vec`, 23 and 24 the next tree's runs. -/
def one1 : Cut2 where
  i := 7629
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1344 (.var 20), fw 1352 (.var 21), fw 1360 (.var 22), fw 1280 (.var 23), fw 1288 (.var 24)]
  bounds := frameBounds [(992, 16), (672, 16)]
  ret := 7640

@[inherit_doc one1] def one2 : Cut2 where
  i := 7640
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1344 (.var 20), fw 1352 (.var 21), fw 1360 (.var 22), fw 1320 (.var 23), fw 1328 (.var 24)]
  bounds := frameBounds [(992, 16)]
  ret := 7652

/-- Ghosts: 20 to 25 the first two trees' `Vec`s, 26 to 28 the third's, 29 to 31 the numbers of the folded groups, 32 that of the tasks. -/
def envA : Cut2 where
  i := 7652
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1344 (.var 26), fw 1352 (.var 27), fw 1360 (.var 28), fw 672 (.var 20), fw 680 (.var 21), fw 688 (.var 22), fw 696 (.var 23), fw 704 (.var 24), fw 712 (.var 25), fw 1416 (.var 29), fw 1424 (.var 30), fw 1432 (.var 31),
    fw 664 (.var 32)]
  bounds := frameBounds [(992, 16), (992, 32), (1024, 32)]

/-! ## What the walks give -/

def coarsenC (ret : Nat) : Stop := .call "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr7coarsen" ret

def runR : List (Reg64 × Sym) := [(.rbp, .reg .rbp), (.rdi, .ptr 0 ((1344 + 8 : Nat) : Int)), (.rsi, .var 23), (.rdx, .var 24)]

def wWide : List Want :=
  [{ call := true, stop := some (coarsenC 7629), regs := runR, wr := [(1472, 1664)], words := (List.range 24).map fun i ↦ (1472 + 8 * i, .var (20 + i / 4 % 3)) }]

def wOne1 : List Want := [{ call := true, stop := some (coarsenC 7640), regs := runR, wr := [(672, 696), (992, 1016)], words := [(672, .var 20), (680, .var 21), (688, .var 22)] }]

def wOne2 : List Want := [{ call := true, stop := some (coarsenC 7652), regs := runR, wr := [(696, 720), (992, 1016)], words := [(696, .var 20), (704, .var 21), (712, .var 22)] }]

/-- The places that the environment's words point to. -/
def envO : List Nat := [648, 1728, 1416, 992, 1216, 1472, 2312]

/-- The number of all folded groups. -/
def sumS : Sym := .bin .add .W64 (.var 31) (.bin .add .W64 (.var 29) (.var 30))

def fewC : SBool := .or (.cmp .ult .W64 sumS (.lit 256)) (.cmp .eq .W64 sumS (.lit 256))

def wEnvA : List Want :=
  let w : Want := { regs := [(.rbp, .reg .rbp), (.r14, .var 32)], wr := [(720, 744), (992, 1064), (2128, 2184)]
                    words := ((List.range 9).map fun i ↦ (992 + 8 * i, .var (20 + i))) ++ (List.range 7).map fun i ↦ (2128 + 8 * i, .ptr 0 ((envO.getD i 0 + 8 : Nat) : Int)) }
  [{ w with stop := some (.at 7718), conds := [(fewC, true)] }, { w with stop := some (.at 7685), conds := [(fewC, false)] }]

end

public section

theorem wide_ok : walkOk code jumpTargets [] wide wWide = true ∧ staysB wrV wWide = true := by decide +kernel
theorem one1_ok : walkOk code jumpTargets [] one1 wOne1 = true ∧ staysB wrV wOne1 = true := by decide +kernel
theorem one2_ok : walkOk code jumpTargets [] one2 wOne2 = true ∧ staysB wrV wOne2 = true := by decide +kernel
theorem envA_ok : walkOk code jumpTargets [7685, 7718] envA wEnvA = true ∧ staysB wrV wEnvA = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Vert
