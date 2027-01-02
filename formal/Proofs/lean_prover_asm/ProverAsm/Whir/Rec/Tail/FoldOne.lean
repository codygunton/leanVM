module

public import ProverAsm.Whir.Rec.Tail.Fold
import ProverAsm.Whir.Rec.Tail.Walks
import all ProverAsm.Whir.Rec.Tail.Walks
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The last level's sumcheck: the last round's folds (x86-64)

`tail_fold_one`: where two scalars are left (directive 7991), the code folds each table to one scalar itself, in two new blocks. No one reads them: the code only frees them. So nothing is said of their values.
-/

namespace ProverAsm.Whir.Rec.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Whir.Rec.Rounds
open ProverAsm.Model.Transcript (ProverState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

public section

theorem site_one : (8028, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length ∧ (8095, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {X P own : List (BitVec 64 × Nat)} {k : Nat} {ps : ProverState} {pb : PsBufs} {sp : Sponge} {st s0 : MachineState} {R : MachineState → Prop}

/-- What the arithmetic of both folds writes in the frame. -/
def wroteG : List (Nat × Nat) := [(48, 64), (96, 112), (224, 240), (560, 576)]

/-- **A refused block of a scalar**: the code calls `handle_alloc_error`. -/
private theorem refused_box (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ1 lines own st.data) {i ret : Nat} {S0 : SState} {cs : List (SBool × Bool)}
    (hw : run recCode jt cuts (Tail.atZ i ret).i (Tail.atZ i ret).S = some [⟨cs, S0, .call handleAllocErrorLabel ret⟩]) (h0 : reg st.data .rax = 0) (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st)
    (stop : ∀ st', Reaches s0 st' → RefusedExit st' → R st') : Eventually (step1 Host.exe) R st := by
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] (Tail.atZ i ret) g := rfl
  refine seg_walk H hS hp hk hw hA none_extra hpc (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun st3 hl3 hr3 ↦ .done _ (stop st3 hr3 (.inr hl3.2.2.1)), trivial⟩
  simp only [Tail.atZ, List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl
  exacts [.inl rfl, .inr (.inr h0)]

/-- **The regions of a fold of two scalars**: the shuffle's table, the two scalars at the start of the block `b`, the new block `c`. -/
theorem scalar_regions (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ1 lines own st.data) {b c : BitVec 64 × Nat} (hb : b ∈ own) (hc : c ∈ own) (hne : b ≠ c) (h48 : 48 ≤ b.2) (h24 : 24 ≤ c.2) :
    Extra S m0 st.data [(addrOf ".LCPI660_0", 16), (off b.1 0, 48), (off c.1 0, 24)] ∧ (addrOf ".LCPI660_0").toNat % 16 = 0 := by
  have H := home_of hE hI htb
  obtain ⟨e1, e2, e3⟩ := shuffle_region hE hI htb (by decide) (Nat.le_trans (by decide) hS) hk
  refine ⟨e1.cons ((extra_one H hk hb (o := 0) (n := 48) (Nat.succ_pos 47) (by omega)).cons (extra_one H hk hc (o := 0) (n := 24) (Nat.succ_pos 23) (by omega)) fun r' hr' ↦ ?_) fun r' hr' ↦ ?_, e2⟩
  · obtain rfl := List.mem_singleton.mp hr'
    exact parts_apart H hk hb hc hne (Nat.succ_pos 47) (Nat.succ_pos 23) (by omega) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact e3 b hb _ _ (Nat.succ_pos 47) (by omega)
    · exact e3 c hc _ _ (Nat.succ_pos 23) (by omega)

/-- **The folds of the last round.** -/
theorem tail_fold_one (hp : Placed recCode k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) {pp pw cp cw : BitVec 64} {np nw : Nat} {p w : Array E} {live : Prop} (hlive : ¬ live)
    (h : Way rt S σ T pool wp tb cell sc a m0 mA X recFrame [(pp, np), (pw, nw)] ps σ1 lines pb sp st.data) (hroom : 48 ≤ np ∧ 48 ≤ nw) (r12 : reg st.data .r12 = pp) (r15 : reg st.data .r15 = BitVec.ofNat 64 2)
    (rbx : reg st.data .rbx = pw) (w88 : FrWord m0 88 2 st.data) (w16 : FrWord m0 16 cp.toNat st.data) (hcp : cp ≠ 0) (w8 : FrWord m0 8 cw.toNat st.data) (hpc : st.pc = Host.addrOf (k + 7991)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st', FoldedAt rt S σ T pool wp tb cell sc a m0 mA X ps live p w 1 pw nw cw (reg st.data .r14) st'.data → FrSame m0 recFrame frN wroteF st.data.dmem st'.data.dmem →
      st'.pc = Host.addrOf (k + 8168) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  set rest := X ++ pb.blocks with hrest
  let own0 := [(pp, np), (pw, nw)] ++ rest
  -- Directive 7991 to 8021.
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, pp, BitVec.ofNat 64 2, pw, BitVec.ofNat 64 2]
  have hA : WideAt m0 recFrame [] atF g := rfl
  refine seg_walk H hS8 hp h.kept wF hA none_extra hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atF, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inr r12), .inr (.inr r15), .inr (.inr rbx)]
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, w88⟩⟩
  swap
  · have hc : (CmpOp.apply .ult .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 2) || CmpOp.apply .eq .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 2)) = false := hl1.2.1.1
    exact absurd hc (by decide)
  obtain ⟨M1, -, rg1, -⟩ := seg_leaf (own1 := own0) H hAr hS8 h.kept hA none_extra (fun _ h ↦ h) hl1 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) (frame_lim (by decide))
  -- The first `malloc`.
  obtain ⟨hExL, hgwL⟩ := got_region H M1.kept (l := "malloc") (by decide)
  let gL := gv st1.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "malloc"]
  have hAL : WideAt m0 recFrame [(gotAddr "malloc", 8)] atL gL := rfl
  refine seg_walk H hS8 hp M1.kept wL hAL hExL hl1.2.2 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨rfl, trivial⟩ hr1 ⟨fun st2 hl2 hr2 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgwL⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · simp only [atL, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    exacts [wide_aligned H hAL (by decide) (by omega) (o := 288) (by decide) (by decide), wide_aligned H hAL (by decide) (by omega) (o := 48) (by decide) (by decide), wide_aligned H hAL (by decide) (by omega) (o := 96) (by decide) (by decide)]
  obtain ⟨M2, -, rg2, -⟩ := seg_leaf (own1 := own0) H hAr hS8 M1.kept hAL hExL (fun _ h ↦ h) hl2 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8), (0, 56, 72), (0, 104, 120)]) (by decide +kernel) (frame_lim (by decide))
  have M2 := (M1.trans_keep M2).norm (L' := wroteG) (by decide)
  refine malloc_mid hmal H hAr hSr site_one.1 M2 hl2.2.2.1 hl2.2.2.2 hr2 (n := 24) (by decide) (by rw [rg2 .rdi (v := .lit 24) rfl]; rfl)
    (fun st3 σ3 M3 p3 h0 _ r3 hst ↦ refused_box H hS8 hp M3.kept wZ1 h0 p3 (.refl st3) fun st' h1 h2 ↦ stop _ (hst st' h1 h2)) fun st3 σ3 M3 p3 h0 hno hsv3 r3 ↦ ?_
  obtain ⟨b1, hb1⟩ : ∃ b, b = reg st3.data .rax := ⟨_, rfl⟩
  rw [← hb1] at M3 h0 hno
  have mp : (pp, np) ∈ (b1, 24) :: own0 := List.mem_cons_of_mem _ List.mem_cons_self
  have mw : (pw, nw) ∈ own0 := List.mem_cons_of_mem _ List.mem_cons_self
  have keep3 : ∀ {r : Reg64} {v : Sym}, calleeSaved r = true → wF.S0.reg r = some v → wL.S0.reg r = some (.reg r) → reg st3.data r = v.eval (atF.envAt k g st.data) := fun hc h1 h2 ↦ (hsv3 _ hc).trans ((rg2 _ h2).trans (rg1 _ h1))
  have x12 : reg st3.data .r12 = pp := keep3 rfl (v := .var 19) rfl rfl
  have nz : ∀ {x y : BitVec 64} {c : Bool}, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = c → (x = 0 ↔ c = true) := fun h ↦ by rw [Weights.and_same] at h; exact is_eq h
  -- The polynomial's scalar.
  obtain ⟨hE3, al3⟩ := scalar_regions hE hI htb hS8 M3.kept mp List.mem_cons_self (fun he ↦ hno (he ▸ List.mem_cons_self)) hroom.1 (Nat.le_refl 24)
  let g3 := gv st3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [addrOf ".LCPI660_0", off pp 0, off b1 0, 0, b1]
  have hA3 : WideAt m0 recFrame [(addrOf ".LCPI660_0", 16), (off pp 0, 48), (off b1 0, 24)] atM g3 := rfl
  refine seg_walk H hS8 hp M3.kept wM hA3 hE3 p3 (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial⟩ r3 ⟨fun st4 hl4 _ ↦ ?_, fun st4 hl4 r4 ↦ ?_, trivial⟩
  · simp only [atM, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr hb1.symm)
    · refine .inr (.inr (x12.trans ?_))
      show _ = (atM.envAt k g3 st3.data).base 2 + BitVec.ofInt 64 0
      rw [wide_base' (i := 1) hA3 rfl, ofInt0]
      exact (off0 _).symm
    · exact .inr (.inr (keep3 rfl (v := .var 20) rfl rfl))
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine ⟨2, _, rfl, rfl, ?_⟩
    show b1 = off b1 0 + BitVec.ofInt 64 0
    rw [ofInt0]
    exact (off0 _).symm
  · simp only [atM, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · show (BinOp.apply .and .W64 ((atM.envAt k g3 st3.data).base 1 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [wide_base' (i := 0) hA3 rfl, ofInt0, and_15, al3]
      decide
    exacts [wide_aligned H hA3 (by decide) (by omega) (o := 48) (by decide) (by decide), wide_aligned H hA3 (by decide) (by omega) (o := 96) (by decide) (by decide), wide_aligned H hA3 (by decide) (by omega) (o := 224) (by decide) (by decide),
      wide_aligned H hA3 (by decide) (by omega) (o := 560) (by decide) (by decide)]
  · exact absurd ((nz (y := 0) hl4.2.1.1).mpr rfl) h0
  obtain ⟨M4, -, rg4, -⟩ := seg_leaf (own1 := own0) H hAr hS8 M3.kept hA3 hE3 M3.sub hl4 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 232, 248), (0, 568, 584), (3, 0, 24)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨2, (off b1 0, 24), rfl, rfl, Nat.le_refl _, _, List.mem_cons_self, hno, (part H M3.kept List.mem_cons_self (Nat.le_refl 24)).2.2.1⟩
  have M4 := (M3.trans_keep M4).norm (L' := wroteG) (by decide)
  -- The second `malloc`.
  obtain ⟨hE5, hgw5⟩ := got_region H M4.kept (l := "malloc") (by decide)
  let g5 := gv st4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "malloc"]
  have hA5 : WideAt m0 recFrame [(gotAddr "malloc", 8)] atM2 g5 := rfl
  refine seg_walk H hS8 hp M4.kept wM2 hA5 hE5 hl4.2.2 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ r4 ⟨fun st5 hl5 r5 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw5⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  obtain ⟨M5, -, rg5, -⟩ := seg_leaf (own1 := own0) H hAr hS8 M4.kept hA5 hE5 M4.sub hl5 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (frame_lim (by decide))
  have M5 := (M4.trans_keep M5).norm (L' := wroteG) (by decide)
  refine malloc_mid hmal H hAr hSr site_one.2 M5 hl5.2.2.1 hl5.2.2.2 r5 (n := 24) (by decide) (by rw [rg5 .rdi (v := .lit 24) rfl]; rfl)
    (fun st6 σ6 M6 p6 h0 _ r6 hst ↦ refused_box H hS8 hp M6.kept wZ2 h0 p6 (.refl st6) fun st' h1 h2 ↦ stop _ (hst st' h1 h2)) fun st6 σ6 M6 p6 h06 hno6 hsv6 r6 ↦ ?_
  obtain ⟨b2, hb2⟩ : ∃ b, b = reg st6.data .rax := ⟨_, rfl⟩
  rw [← hb2] at M6 h06 hno6
  have keep6 : ∀ {r : Reg64}, calleeSaved r = true → wM.S1.reg r = some (.reg r) → wM2.S0.reg r = some (.reg r) → reg st6.data r = reg st3.data r := fun hc h1 h2 ↦ (hsv6 _ hc).trans ((rg5 _ h2).trans (rg4 _ h1))
  have y12 : reg st6.data .r12 = pp := ((hsv6 .r12 rfl).trans ((rg5 .r12 (v := .reg .r12) rfl).trans (rg4 .r12 (v := .ptr 2 0) rfl))).trans (by
    show (atM.envAt k g3 st3.data).base 2 + BitVec.ofInt 64 0 = _
    rw [wide_base' (i := 1) hA3 rfl, ofInt0]
    exact off0 _)
  have ybp : reg st6.data .rbp = b1 := (hsv6 .rbp rfl).trans ((rg5 .rbp (v := .reg .rbp) rfl).trans (rg4 .rbp (v := .var 22) rfl))
  have ybx : reg st6.data .rbx = pw := (keep6 rfl rfl rfl).trans (keep3 rfl (v := .var 21) rfl rfl)
  have y14 : reg st6.data .r14 = reg st.data .r14 := (keep6 rfl rfl rfl).trans (keep3 rfl (v := .reg .r14) rfl rfl)
  have v88 : FrWord m0 88 2 st6.data := M6.word w88 (by decide) (by decide)
  -- The weight's scalar.
  obtain ⟨hE7, al7⟩ := scalar_regions hE hI htb hS8 M6.kept (b := (pw, nw)) (c := (b2, 24)) (M6.sub _ mw) List.mem_cons_self (fun he ↦ hno6 (he ▸ List.mem_cons_of_mem _ mw)) hroom.2 (Nat.le_refl 24)
  let g7 := gv st6.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [addrOf ".LCPI660_0", off pw 0, off b2 0, 0, b2, b1]
  have hA7 : WideAt m0 recFrame [(addrOf ".LCPI660_0", 16), (off pw 0, 48), (off b2 0, 24)] atO g7 := rfl
  refine seg_walk H hS8 hp M6.kept wO hA7 hE7 p6 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial⟩ r6 ⟨fun st7 hl7 _ ↦ ?_, fun st7 hl7 r7 ↦ ?_, trivial⟩
  · simp only [atO, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr hb2.symm)
    · refine .inr (.inr (ybx.trans ?_))
      show _ = (atO.envAt k g7 st6.data).base 2 + BitVec.ofInt 64 0
      rw [wide_base' (i := 1) hA7 rfl, ofInt0]
      exact (off0 _).symm
    · exact .inr (.inr ybp)
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, v88⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hp'
    refine ⟨2, _, rfl, rfl, ?_⟩
    show b2 = off b2 0 + BitVec.ofInt 64 0
    rw [ofInt0]
    exact (off0 _).symm
  · simp only [atO, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · show (BinOp.apply .and .W64 ((atO.envAt k g7 st6.data).base 1 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [wide_base' (i := 0) hA7 rfl, ofInt0, and_15, al7]
      decide
    exacts [wide_aligned H hA7 (by decide) (by omega) (o := 48) (by decide) (by decide), wide_aligned H hA7 (by decide) (by omega) (o := 224) (by decide) (by decide), wide_aligned H hA7 (by decide) (by omega) (o := 560) (by decide) (by decide)]
  · exact absurd ((nz (y := 0) hl7.2.1.1).mpr rfl) h06
  obtain ⟨M7, fw7, rg7, -⟩ := seg_leaf (own1 := own0) H hAr hS8 M6.kept hA7 hE7 M6.sub hl7 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 104, 112), (3, 0, 24)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨2, (off b2 0, 24), rfl, rfl, Nat.le_refl _, _, List.mem_cons_self, fun hx ↦ hno6 (List.mem_cons_of_mem _ hx), (part H M6.kept List.mem_cons_self (Nat.le_refl 24)).2.2.1⟩
  have M7 := (M6.trans_keep M7).norm (L' := wroteG) (by decide)
  have z96 : FrWord m0 96 b1.toNat st7.data := fw7 (o := 96) (v := .var 23) (by decide +kernel)
  have z16 : FrWord m0 16 cp.toNat st7.data := M7.word w16 (by decide) (by decide)
  have z8 : FrWord m0 8 cw.toNat st7.data := M7.word w8 (by decide) (by decide)
  have hW7 := (h.step (P' := [(b2, 24), (b1, 24), (pp, np), (pw, nw)]) M7 (fun b hb ↦ List.mem_append_right _ hb) (by decide)).perm (P' := [(pp, np), (pw, nw), (b1, 24), (b2, 24)])
    (List.perm_iff_count.mpr fun x ↦ by simp only [List.count_cons, List.count_nil]; omega)
  -- The old polynomial is freed.
  obtain ⟨hE8, hgw8⟩ := got_region H hW7.kept (l := "free") (by decide)
  let g8 := gv st7.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "free", pp, cp]
  have hA8 : WideAt m0 recFrame [(gotAddr "free", 8)] atO2 g8 := rfl
  refine seg_walk H hS8 hp hW7.kept wO2 hA8 hE8 hl7.2.2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ r7 ⟨fun st8 hl8 _ ↦ ?_, fun st8 hl8 r8 ↦ ?_, trivial⟩
  · simp only [atO2, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [.inl rfl, .inr (.inr ((rg7 .r12 (v := .reg .r12) rfl).trans y12))]
  · simp only [atO2, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    exacts [⟨rfl, .inl ⟨rfl, by decide, z16⟩⟩, ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw8⟩⟩]
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · exact absurd ((test_zero hl8.2.1.1).mpr rfl) hcp
  obtain ⟨M8, -, rg8, -⟩ := seg_leaf (own1 := [(pw, nw), (b1, 24), (b2, 24)] ++ rest) H hAr hS8 hW7.kept hA8 hE8 (fun b hb ↦ List.mem_cons_of_mem _ hb) hl8 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (frame_lim (by decide))
  refine way_free hfree H hAr hSr hW7 M8 (by decide) (rg8 .rdi (v := .var 19) rfl) hl8.2.2.1 r8 fun st9 σ9 hW9 M9 _ p9 hsv9 r9 ↦ ?_
  rw [hl8.2.2.2] at p9
  -- The sizes, both 1.
  let g10 := gv st9.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA10 : WideAt m0 recFrame [] (atN 8162 0) g10 := rfl
  refine seg_walk H hS8 hp hW9.kept wP hA10 none_extra p9 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ r9 ⟨fun st10 hl10 r10 ↦ ?_, trivial⟩
  obtain ⟨M10, fw10, rg10, -⟩ := seg_leaf (own1 := [(pw, nw), (b1, 24), (b2, 24)] ++ rest) H hAr hS8 hW9.kept hA10 none_extra (fun _ h ↦ h) hl10 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 56, 64), (0, 96, 104)]) (by decide +kernel) (frame_lim (by decide))
  have M910 := (M9.trans_keep M10).norm (L' := [(48, 56), (88, 96)]) (by decide)
  have hW10 := hW9.step M10 (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have last : ∀ {r : Reg64}, calleeSaved r = true → wO.S1.reg r = some (.reg r) → wO2.S1.reg r = some (.reg r) → wP.S0.reg r = some (.reg r) → reg st10.data r = reg st6.data r := fun hc h1 h2 h3 ↦
    (rg10 _ h3).trans ((hsv9 _ hc).trans ((rg8 _ h2).trans (rg7 _ h1)))
  have one : BitVec.ofNat 64 1 ≠ (0 : BitVec 64) := by decide
  refine cont st10 ⟨σ9, lines, pb, sp, b1, b2, 24, 24, BitVec.ofNat 64 1, BitVec.ofNat 64 1, hW10, fun hl ↦ absurd hl hlive, ?_, rg10 .rbp (v := .lit 1) rfl, one, M910.word z96 (by decide) (by decide), fw10 (o := 48) (v := .lit 1) (by decide +kernel), one,
    rg10 .r15 (v := .lit 1) rfl, fw10 (o := 88) (v := .lit 1) (by decide +kernel), ?_, M910.word z8 (by decide) (by decide), (last rfl rfl rfl rfl).trans y14⟩ ((M7.frame.trans M910.frame).mono (by decide)) hl10.2.2 r10
  · exact (rg10 .r13 (v := .reg .r13) rfl).trans ((hsv9 _ rfl).trans ((rg8 .r13 (v := .reg .r13) rfl).trans (rg7 .r13 (v := .var 22) rfl)))
  · exact (rg10 .rbx (v := .reg .rbx) rfl).trans ((hsv9 _ rfl).trans ((rg8 .rbx (v := .reg .rbx) rfl).trans ((rg7 .rbx (v := .ptr 2 0) rfl).trans (by
      show (atO.envAt k g7 st6.data).base 2 + BitVec.ofInt 64 0 = _
      rw [wide_base' (i := 1) hA7 rfl, ofInt0]
      exact off0 _))))

end

#guard_axioms tail_fold_one

end

end ProverAsm.Whir.Rec.Tail
