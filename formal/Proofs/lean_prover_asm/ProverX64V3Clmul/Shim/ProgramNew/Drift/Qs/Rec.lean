module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.CopyRun
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `quicksort`: the recursion on the right part, and the next turn

- `rd1_step`: the first partition's left part empty, the equal partition (`e0`) of the same entries; else
  the recursive call on the right part, with the pivot's copy in the frame as the ancestor (`rec_pre`).
- `rq_step`: after the call, the loop on the left part, or the small sort.
- `rd2_step`: after the equal partition, the loop on the right part, with no ancestor, or the small sort.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverX64V3Clmul.Isa.FieldKClosure04
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

theorem c_rq : WCut rq [] [] := wcut_q _ _ _ _ _ _

/-- At the small sort: `cur`, at most `32` entries. -/
def PSs (m0 : MachineData) (xs : List Ent) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ A cur B, (A ++ cur ++ B).Perm xs ∧ Sl m0 d.dmem A cur B ∧ g 20 = Vo m0 (32 * A.length) ∧
    (g 21).toNat = cur.length ∧ cur.length ≤ 32

/-- After the recursive call: the left part `X`, its length at ghost 32. -/
structure PRq (m0 : MachineData) (xs : List Ent) (rm : List (BitVec 64 × Nat)) (L : Nat) (A X B : List Ent)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  perm : (A ++ X ++ B).Perm xs
  sl : Sl m0 d.dmem A X B
  adr : g 20 = Vo m0 (32 * A.length)
  len : (g 32).toNat = X.length
  adr1 : g 24 = Vo m0 (32 * (A.length + 1))
  lim : (g 22).toNat ≤ L
  l32 : (g 22).toNat < 2 ^ 32
  anc : g 23 = 0 ∨ g 23 ≠ 0 ∧ (g 23, 32) ∈ rm

theorem PLp.mono {m0 : MachineData} {xs : List Ent} {rm : List (BitVec 64 × Nat)} {L L' : Nat} {A cur B : List Ent}
    {g : Nat → BitVec 64} {d : MachineData} (h : PLp m0 xs rm L A cur B g d) (hL : L ≤ L') :
    PLp m0 xs rm L' A cur B g d :=
  ⟨{ h.1 with lim := h.1.lim.trans hL }, h.2⟩

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs A cur B : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {st : MachineState}

/-- At a cut, weaker facts. -/
theorem atq_mono {C : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} (h : AtQ rt σ S m0 k C Q st)
    (hQ : ∀ g d, Q g d → Q' g d) : AtQ rt σ S m0 k C Q' st := by
  obtain ⟨g, hA⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hA.p
  exact ⟨g, hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h1, h2, h3, h4, h5, hQ _ _ h6⟩

/-! ## The ancestor in the frame -/

/-- The pivot's copy in the frame, at byte `56`. -/
theorem frame_anc (hb : Base rt S σ xs rm m0) (hS : F ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 56).toNat = (rspOf m0).toNat - F + 56 := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hF : F = 144 := rfl
  have h1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := F) (by omega)
  rw [toNat_add_ofNat _ _ (by omega), h1]

/-- **The callee's regions with the ancestor**: the pivot's copy is above the callee's return address,
in the function's own frame. -/
theorem anc_regions (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {S' : Nat} (hS' : S' + F ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ x ∈ rs, Kit.RangeOk σ S m0 x) (hpw : rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2) :
    Regions σ d S' (rs ++ [(rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 56, 32)]) := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hF : F = 144 := rfl
  have h56 := frame_anc hb hS
  have h1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := F) (by omega)
  have hsub : (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - F - S' := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [h1]; omega), h1]
  obtain ⟨hr, hp⟩ := Kit.callee_regions hb hd hS' hrs hpw
  refine ⟨fun x hx => ?_, List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hr x hx
    rw [List.mem_singleton] at hx
    subst hx
    show OffStack d S' (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 56) 32 ∧
      (∀ i < 32, ¬σ.own (off (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 56) i)) ∧
      GotApart (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 56) 32
    refine ⟨⟨?_, ?_⟩, fun i hi => ?_, fun l hl j hj hin => ?_⟩
    · unfold NoWrap; omega
    · unfold Apart; rw [hd, hsub]; omega
    · have ht : (off (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 56) i).toNat = (rspOf m0).toNat - F + 56 + i := by
        rw [off, toNat_add_ofNat _ _ (by omega), h56]
      exact (hb.frame_ok hS (by rw [ht]; omega) (by rw [ht]; omega)).2.2
    · rw [inRange_iff (by omega), h56] at hin
      exact hb.1.2.2.2.2.2 l hl j hj (hb.frame_ok hS (by omega) (by omega)).1
  · rw [List.mem_singleton] at hy
    subst hy
    have hap := (hrs x hx).1.2
    unfold Apart at hap ⊢
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
    simp only
    omega

/-- **The recursion's precondition** on the part `M` of the slice. -/
theorem rec_pre (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (h14 : xs.length ≤ 2 ^ 14) (hK : xs.length ≤ Kn m0)
    {S' : Nat} (hS' : S' + F ≤ S) {d : MachineData} (hrt : RtPre rt S' σ d) (hdf : d.df = false)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) (hk : Kept m0.dmem d.dmem) {P M R : List Ent}
    (hv : Sl m0 d.dmem P M R) (hl : P.length + M.length + R.length = xs.length) (h0 : 0 < M.length)
    (hrdi : reg d .rdi = Vo m0 (32 * P.length)) (hrsi : (reg d .rsi).toNat = M.length)
    (hrdx : reg d .rdx = reg m0 .rdx) (hrcx : reg d .rcx = reg m0 .rcx) (hr8 : (reg d .r8).toNat ≤ L)
    (hr9 : reg d .r9 = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 56) : QsPre rt S' σ L M d := by
  have hF : F = 144 := rfl
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hend := hb.v_end
  have h56 := frame_anc hb hS
  have hwin : InVS m0 xs (Vo m0 (32 * P.length), 32 * M.length) := v_win hb (by omega)
  have hscr : InVS m0 xs (reg m0 .rdx, 32 * Kn m0) := .inr ⟨le_rfl, le_rfl⟩
  refine ⟨hrt, (by call_rule hdf), by rw [hrdi]; exact hv.2.1, hrsi, by omega,
    by rw [hrdx, hrcx]; exact fun i hi => hk _ (hb.2.2.2.1 i hi),
    by rw [hrcx]; exact (show M.length ≤ xs.length by omega).trans hK, (Nat.mod_le _ _).trans hr8, .inr ⟨?_, ?_, ?_⟩,
    by rw [hrdi, v_toNat hb (by omega)]; omega⟩
  · rw [hr9]
    intro h
    rw [h, show (0 : BitVec 64).toNat = 0 from rfl] at h56
    omega
  · rw [hr9]
    intro i hi
    have ht : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 56 + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - F + 56 + i := by
      rw [toNat_add_ofNat _ _ (by omega), h56]
    exact hk _ (hb.frame_ok hS (by rw [ht]; omega) (by rw [ht]; omega)).2.1
  · rw [hrdi, hrdx, hrcx, hr9]
    refine anc_regions hb hS hS' hd (rs := [(Vo m0 (32 * P.length), 32 * M.length), (reg m0 .rdx, 32 * Kn m0)])
      (fun y hy => ?_) (List.pairwise_pair.mpr ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (Kit.InVS.ok hb hwin).1
      · exact (Kit.InVS.ok hb hscr).1
    · have := vt_disj hb (a := 32 * P.length) (n := 32 * M.length) (b := 0) (n' := 32 * Kn m0) (by omega)
        (by omega) (by omega)
      rwa [to0] at this

/-! ## The steps -/

/-- **After the first partition.** -/
theorem rd1_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) (h14 : xs.length ≤ 2 ^ 14)
    (hK : xs.length ≤ Kn m0) {Sr : Nat} (hqs : QsSpec rt Sr L) (hSr : Sr + F ≤ S)
    (h : AtQ rt σ S m0 k rd1 (PRd false m0 xs rm L A cur B) st) :
    Eventually (step1 Host.exe) (fun s =>
      (∃ cur', cur'.length = cur.length ∧ AtQ rt σ S m0 k e0 (PP0 m0 xs rm L A cur' B) s) ∨
        ∃ X, X.length < cur.length ∧ AtQ rt σ S m0 k rq (fun g d => ∃ B', PRq m0 xs rm L A X B' g d) s) st := by
  obtain ⟨g, hA⟩ := h
  have e18 := c_rd1.got hA
  obtain ⟨-, -, -, -, -, pp, X, Y, h, hbk⟩ := hA.p
  have hlc := h.two.loop
  have hl := hlc.size
  have hbig := hlc.big
  have hsum := h.two.sum
  have hpos := h.two.pos
  simp only [pside, Bool.false_eq_true, ↓reduceIte] at hpos
  have hrl : Y.reverse.length = Y.length := List.length_reverse
  have hperm : (A ++ X ++ (Y.reverse ++ B)).Perm xs := by
    refine List.Perm.trans ?_ hlc.perm
    have : (X ++ Y.reverse).Perm cur := ((List.reverse_perm Y).append_left X).trans h.two.perm
    simpa only [List.append_assoc] using (this.append_left A).append_right B
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wRd1 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ?_), fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the left part empty
    have hc1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 32) (g 32)) (BitVec.ofNat 64 0) = true := hc.1
    rw [and_self0 h.two.cnt, decide_eq_true_eq] at hc1
    obtain rfl := List.eq_nil_of_length_eq_zero hc1
    rw [List.length_nil, Nat.zero_add] at hsum
    have hsl := (hbk.done (by simpa using hsum)).2
    rw [List.append_nil] at hsl hperm
    rw [← List.append_assoc] at hperm
    exact ⟨Y.reverse, hrl.trans hsum, _, leafN hb hS c_rd1.frame e18 c_e0 hA hm hpc okRd1E0 rfl
      ⟨⟨hperm, hlc.adr, hlc.len.trans (by omega), hlc.adr1, by omega, hlc.lim, hlc.l32, hlc.anc⟩,
        sl_leaf hb hS hA c_rd1.frame hm fr_Rd10 (by omega) hsl, pp,
        ⟨by have := h.two.piv.lt; omega, h.two.piv.adr, h.two.piv.idx⟩⟩⟩
  · -- `mid ≤ len`
    have hc1 : CmpOp.apply .ult .W64 (g 21) (g 32) = true := hc.1
    rw [ultN hlc.len h.two.cnt, decide_eq_true_eq] at hc1
    omega
  · -- the recursive call
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := wRd1_call
    obtain ⟨hww, -⟩ := Kit.ww_of_callOk2 okRd1Rq
    obtain ⟨hrt, hdf1, hrsp, hk01⟩ := callee_pre hb hS hSr c_rd1 hA hm hww c0
    have hlP : (A ++ X).length + Y.reverse.length + B.length = xs.length := by
      rw [List.length_append]; omega
    have hsl : Sl m0 s.data.dmem (A ++ X) Y.reverse B :=
      sl_leaf hb hS hA c_rd1.frame hm fr_Rd12 hlP (hbk.done hsum).2
    have hrdi : reg s.data .rdi = Vo m0 (32 * (A ++ X).length) := by
      rw [show reg s.data .rdi = _ from hm.regs .rdi _ c1, List.length_append]
      show BinOp.apply .add .W64 (g 20) (g 38) = _
      rw [hlc.adr, h.two.cntB]; exact addR (by omega)
    have hrsi : (reg s.data .rsi).toNat = Y.reverse.length := by
      rw [show reg s.data .rsi = g 45 from hm.regs .rsi _ c2, hrl]; exact h.cnt
    have hrdx : reg s.data .rdx = reg m0 .rdx := (hm.regs .rdx _ c3).trans (hA.fixed.regs .rdx)
    have hrcx : reg s.data .rcx = reg m0 .rcx := (hm.regs .rcx _ c4).trans (hA.fixed.regs .rcx)
    have hr8 : (reg s.data .r8).toNat ≤ L := by
      rw [show reg s.data .r8 = UnOp.apply (.bytes 0 4) .W64 (g 22) from hm.regs .r8 _ c5, lim_back hlc.l32]
      exact hlc.lim
    have hr9 : reg s.data .r9 = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 56 := by
      rw [show reg s.data .r9 = _ from hm.regs .r9 _ c6]
      show (rd1.envAt k g st.data).base 0 + BitVec.ofInt 64 56 = _
      rw [Kit.base_of (B := rd1) (r := 0) (j := 17) (n := F + 8) c_rd1.frame.1, Kit.base17 hA]
      rfl
    refine (sort_call hb hS (by omega) hSr (Q' := fun g d => ∃ B', PRq m0 xs rm L A X B' g d)
      (Pc := QsPre rt Sr σ L Y.reverse) (hqs σ Y.reverse) c_rd1 c_rq hA hm c0 hpc rfl okRd1Rq rfl hsl hlP hrdi hrdx hrcx
      (rec_pre hb hS h14 hK hSr hrt hdf1 hrsp hk01 hsl hlP (by omega) hrdi hrsi hrdx hrcx hr8 hr9)
      fun d2 M' hM' h2 => ?_).mono fun s h => .inr ⟨X, by omega, h⟩
    have hlim : gOf σRq (rd1.envAt k g st.data) 22 = g 22 := lim_back hlc.l32
    have hall := h2.all
    rw [List.append_assoc (A ++ X)] at hall
    exact ⟨M' ++ B, ((hM'.append_right B).append_left (A ++ X)).trans hperm, sl_of hall, hlc.adr, h.two.cnt, hlc.adr1,
      by rw [hlim]; exact hlc.lim, by rw [hlim]; exact hlc.l32, hlc.anc⟩

/-- **After the recursive call**: the left part next. -/
theorem rq_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0) {X : List Ent}
    (h : AtQ rt σ S m0 k rq (fun g d => ∃ B', PRq m0 xs rm L A X B' g d) st) :
    Eventually (step1 Host.exe) (fun s => (∃ B', AtQ rt σ S m0 k lp (PLp m0 xs rm L A X B') s) ∨
      AtQ rt σ S m0 k ss (PSs m0 xs) s) st := by
  obtain ⟨g, hA⟩ := h
  have e18 := c_rq.got hA
  obtain ⟨-, -, -, -, -, B', h⟩ := hA.p
  have hl : A.length + X.length + B'.length = xs.length := by
    have := h.perm.length_eq
    simpa only [List.length_append] using this
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wRq ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨B', ?_⟩), fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · have hc1 : (!CmpOp.apply .ult .W64 (g 32) (BitVec.ofNat 64 33)) = true := hc.1
    rw [ultN h.len (toN (by decide)), Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    exact ⟨_, leafN hb hS c_rq.frame e18 c_lp hA hm hpc okRqLp rfl
      ⟨⟨h.perm, h.adr, h.len, h.adr1, by omega, h.lim, h.l32, h.anc⟩,
        sl_leaf hb hS hA c_rq.frame hm fr_Rq0 hl h.sl⟩⟩
  · have hc1 : (!CmpOp.apply .ult .W64 (g 32) (BitVec.ofNat 64 33)) = false := hc.1
    rw [ultN h.len (toN (by decide)), Bool.not_eq_false', decide_eq_true_eq] at hc1
    exact ⟨_, leafN hb hS c_rq.frame e18 c_ss hA hm hpc okRqSs rfl
      ⟨A, X, B', h.perm, sl_leaf hb hS hA c_rq.frame hm fr_Rq1 hl h.sl, h.adr, h.len, by omega⟩⟩

/-- **After the equal partition**: the right part next, shorter by the pivot at least. -/
theorem rd2_step (hp : Placed code k) (hS : F ≤ S) (hb : Base rt S σ xs rm m0)
    (h : AtQ rt σ S m0 k rd2 (PRd true m0 xs rm L A cur B) st) :
    Eventually (step1 Host.exe) (fun s => (∃ A' cur', cur'.length < cur.length ∧
      AtQ rt σ S m0 k lp (PLp m0 xs rm L A' cur' B) s) ∨ AtQ rt σ S m0 k ss (PSs m0 xs) s) st := by
  obtain ⟨g, hA⟩ := h
  have e18 := c_rd2.got hA
  obtain ⟨-, -, -, -, -, pp, X, Y, h, hbk⟩ := hA.p
  have hlc := h.two.loop
  have hl := hlc.size
  have hsum := h.two.sum
  have hpos := h.two.pos
  simp only [pside, ↓reduceIte] at hpos
  have hrl : Y.reverse.length = Y.length := List.length_reverse
  have hperm : (A ++ X ++ Y.reverse ++ B).Perm xs := by
    refine List.Perm.trans ?_ hlc.perm
    have : (X ++ Y.reverse).Perm cur := ((List.reverse_perm Y).append_left X).trans h.two.perm
    simpa only [List.append_assoc] using (this.append_left A).append_right B
  have hsl := (hbk.done hsum).2
  have hlP : (A ++ X).length + Y.reverse.length + B.length = xs.length := by
    rw [List.length_append]; omega
  have e48 : g 48 = Vo m0 (32 * (A ++ X).length) := by rw [List.length_append]; exact h.start rfl
  have hlen : (g 45).toNat = Y.reverse.length := h.cnt.trans hrl.symm
  refine At2.walk hp hA (cuts := cutsP) (jt := jumpTable code) wRd2 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨A ++ X, Y.reverse, by omega, ?_⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · -- `mid ≤ len`
    have hc1 : CmpOp.apply .ult .W64 (g 21) (g 32) = true := hc.1
    rw [ultN hlc.len h.two.cnt, decide_eq_true_eq] at hc1
    omega
  · have hc1 : (!CmpOp.apply .ult .W64 (g 45) (BitVec.ofNat 64 33)) = true := hc.1
    rw [ultN hlen (toN (by decide)), Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    have hlim : gOf σRdN (rd2.envAt k g st.data) 22 = g 22 := lim_back hlc.l32
    refine ⟨_, leafN hb hS c_rd2.frame e18 c_lp hA hm hpc okRd2Lp rfl
      ⟨⟨hperm, e48, hlen, ?_, by omega, by rw [hlim]; exact hlc.lim, by rw [hlim]; exact hlc.l32, .inl rfl⟩,
        sl_leaf hb hS hA c_rd2.frame hm fr_Rd21 hlP hsl⟩⟩
    show BinOp.apply .add .W64 (g 48) (BitVec.ofNat 64 32) = _
    rw [e48]; exact addR (by omega)
  · have hc1 : (!CmpOp.apply .ult .W64 (g 45) (BitVec.ofNat 64 33)) = false := hc.1
    rw [ultN hlen (toN (by decide)), Bool.not_eq_false', decide_eq_true_eq] at hc1
    exact ⟨_, leafN hb hS c_rd2.frame e18 c_ss hA hm hpc okRd2Ss rfl
      ⟨A ++ X, Y.reverse, B, hperm, sl_leaf hb hS hA c_rd2.frame hm fr_Rd22 hlP hsl, e48, hlen, by omega⟩⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
