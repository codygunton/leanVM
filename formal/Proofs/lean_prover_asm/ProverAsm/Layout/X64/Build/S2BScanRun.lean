module

public import ProverAsm.Layout.X64.Build.S2BScanF

/-!
# `split_stack` (S2), its placements' scan: the whole scan

From `c829P` the scan reads the `210` placements and collects the stacked ones: it ends at the sort (`cSort`, two
pairs or more, `XSort`) or at the join (`c907b`, `X907`), the pairs the placed columns in column order, or stops.
Each walk's check is a hypothesis here (`ScanWalks`), the families' modules' `wX_ok`.

- `ScanWalks`: the scan's walk checks;
- `scanB_run`, `scanA_run`, `scan_run`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- **The scan's walk checks**: `c829P`'s, and each family's at every member. -/
structure ScanWalks : Prop where
  w829 : walkOkBG c829P tgt829 f829 = true
  wA : ∀ n ≤ 210, walkOkBG (cA n) (tgtA n) (fA n) = true
  wM1 : ∀ n < 210, walkOkBG (cM1 n) (tgtM1 n) (fM1 n) = true
  wM1b : ∀ n < 210, walkOkBG (cM1b n) (tgtM1b n) (fM1b n) = true
  wB : ∀ n, 1 ≤ n → n ≤ 210 → walkOkBG (cB n) (tgtB n) (fB n) = true
  wBR : ∀ n, 1 ≤ n → n ≤ 210 → walkB (cB n) fBR = true
  wRv : ∀ n, 1 ≤ n → n ≤ 210 → walkOkBG (cRv n) (tgtRv n) (fRv n) = true
  wP : ∀ n, 1 ≤ n → n ≤ 210 → walkOkBG (cPush n) (tgtP n) (fP n) = true

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} [StopOk Stp a]

/-- The scan's end: the sort or the join. -/
abbrev ScanEnd (Stp : MachineState → Prop) (cold : Option Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (a : BuildArgs) (st : MachineState) : Prop :=
  (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 cSort (XSort σs m0 a) g st) ∨
    (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b (X907 σs m0 a) g st) ∨ Stp st

/-- A cut's facts' bound on its index. -/
theorem atB_X {A : Cut2} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st) : ∃ σ, X g σ st.data := by
  obtain ⟨-, -, σ, -, -, hx⟩ := hA.p
  exact ⟨σ, hx⟩

/-- **The scan after the first stacked placement**, from `cB m`. -/
theorem scanB_run (hp : Placed code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hres : ReserveS Stp rt Sr) (hW : ScanWalks) :
    ∀ d m, 210 - m = d → 1 ≤ m → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtQ cold rt S σs T pool wp cell sc a k tb m0 (cB m) (XB σs m0 a m) g st →
      Eventually (step1 Host.exe) (ScanEnd (k := k) Stp cold rt S σs T pool wp cell tb sc m0 a) st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hd hm1 g st hA
    obtain ⟨σ, hx⟩ := atB_X hA
    have hm := hx.2.2.1
    refine (cB_step (Stp := Stp) hp h hS8 hSr hres (hW.wB m hm1 hm) (hW.wBR m hm1 hm) hA).bind fun st2 hs => ?_
    have next : ∀ {g : Nat → BitVec 64} {st : MachineState},
        AtQ cold rt S σs T pool wp cell sc a k tb m0 (cB (m + 1)) (XB σs m0 a (m + 1)) g st →
        Eventually (step1 Host.exe) (ScanEnd (k := k) Stp cold rt S σs T pool wp cell tb sc m0 a) st := fun {g st} hB =>
            by
      obtain ⟨σ', hx'⟩ := atB_X hB
      exact ih (210 - (m + 1)) (by have := hx'.2.2.1; omega) (m + 1) rfl (by omega) hB
    have push : ∀ {g : Nat → BitVec 64} {st : MachineState},
        AtQ cold rt S σs T pool wp cell sc a k tb m0 (cPush (m + 1)) (XP σs m0 a (m + 1)) g st →
        Eventually (step1 Host.exe) (ScanEnd (k := k) Stp cold rt S σs T pool wp cell tb sc m0 a) st := fun {g st} hP =>
            by
      obtain ⟨σ', hx'⟩ := atB_X hP
      have hm' := hx'.2.2.2.1
      exact (cPush_step (Stp := Stp) hp h hS8 (hW.wP (m + 1) (by omega) hm') hP).bind fun st3 hs3 =>
        hs3.elim (fun ⟨_, hB⟩ => next hB) fun h => .done _ (.inr (.inr h))
    rcases hs with ⟨_, hB⟩ | ⟨_, hP⟩ | ⟨_, hRv⟩ | hSo | hJ | hst
    · exact next hB
    · exact push hP
    · obtain ⟨σ', hx'⟩ := atB_X hRv
      have hm' := hx'.2.2.2.1
      exact (cRv_step (Stp := Stp) hp h hS8 (hW.wRv (m + 1) (by omega) hm') hRv).bind fun st3 hs3 =>
        hs3.elim (fun ⟨_, hP⟩ => push hP) fun h => .done _ (.inr (.inr h))
    · exact .done _ (.inl hSo)
    · exact .done _ (.inr (.inl hJ))
    · exact .done _ (.inr (.inr hst))

/-- **The scan before the first stacked placement**, from `cA n`. -/
theorem scanA_run (hp : Placed code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) (hres : ReserveS Stp rt Sr) (hW : ScanWalks) :
    ∀ d n, 210 - n = d → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtQ cold rt S σs T pool wp cell sc a k tb m0 (cA n) (XA σs m0 a n) g st →
      Eventually (step1 Host.exe) (ScanEnd (k := k) Stp cold rt S σs T pool wp cell tb sc m0 a) st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n hd g st hA
    obtain ⟨σ, hx⟩ := atB_X hA
    have hn := hx.2.2.1
    refine (cA_step (Stp := Stp) hp h hS8 hSr hmal (hW.wA n hn) hA).bind fun st2 hs => ?_
    rcases hs with ⟨_, hA'⟩ | ⟨_, hM⟩ | ⟨_, hJ⟩ | hst
    · obtain ⟨σ', hx'⟩ := atB_X hA'
      exact ih (210 - (n + 1)) (by have := hx'.2.2.1; omega) (n + 1) rfl hA'
    · obtain ⟨σ', hx'⟩ := atB_X hM
      have hn' := hx'.2.2.1
      refine (cM1_step (Stp := Stp) hp h hS8 (hW.wM1 n hn') hM).bind fun st3 hs3 => ?_
      rcases hs3 with ⟨_, hM'⟩ | hst
      · refine (cM1b_step (Stp := Stp) hp h hS8 (hW.wM1b n hn') hM').bind fun st4 hs4 => ?_
        rcases hs4 with ⟨_, hB⟩ | hst
        · exact scanB_run hp h hS8 hSr hres hW _ (n + 1) rfl (by omega) hB
        · exact .done _ (.inr (.inr hst))
      · exact .done _ (.inr (.inr hst))
    · exact .done _ (.inr (.inl ⟨_, hJ⟩))
    · exact .done _ (.inr (.inr hst))

/-- **The scan** from `c829P`: to the sort or the join, or a stop. -/
theorem scan_run (hp : Placed code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) (hres : ReserveS Stp rt Sr) (hW : ScanWalks)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c829P (X829 σs m0 a) g st) :
    Eventually (step1 Host.exe) (ScanEnd (k := k) Stp cold rt S σs T pool wp cell tb sc m0 a) st :=
  (c829P_step (Stp := Stp) hp h hS8 hW.w829 hA).bind fun _ hs =>
    hs.elim (fun ⟨_, hA0⟩ => scanA_run hp h hS8 hSr hmal hres hW _ 0 rfl hA0) fun h => .done _ (.inr (.inr h))

end

end

end ProverAsm.Layout.X64.Build
