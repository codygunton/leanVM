module

public import ProverAsm.Bus.X64.Balance.BackWalks
public import ProverAsm.Bus.X64.Balance.Rebase
public import ProverAsm.Whir.Rec.Kit.FrameWalk
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The frees of `leaf::prove_balance`'s return (x86-64)

`Left … K R m1 m`: the blocks `K` go to the caller, the blocks `R` are still to be freed, and what the caller reads is as in `m1`. `walk` is a walk of this stretch; `free_or_skip` and `free_one` are the two forms of its
steps: a block is freed if its capacity is not `0`, or always.

All is stated from an entry `mb`, which is the call's own, or that with the result's bytes in place (`Rebase`).
-/

namespace ProverAsm.Bus.X64.Balance.BackWalks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

/-- The ghosts of this stretch's templates: the GOT slot of `free`, then `vs`. -/
def vals [Kraken.Labels] (vs : List (BitVec 64)) : List (BitVec 64) := gotAddr "free" :: vs

/-- **What a step of this stretch leaves**: the frame and the stack arguments, the blocks `K`, the `ProverState`, every byte that only the caller uses, and the hole. -/
structure Same [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (pst : BitVec 64) (mb : MachineData) (K : List (BitVec 64 × Nat))
    (m m' : MachineData) : Prop where
  fr : FrSame mb 2456 (2456 + 8 + 64) [] m.dmem m'.dmem
  own : OwnSame K m.dmem m'.dmem
  ps : ∀ q, InRange pst proverStateBytes q → m'.dmem.get? q = m.dmem.get? q
  still : ∀ q, Still σ T pool wp cell sc blocks pst mb q → ¬ scratchRet mb S q → m'.dmem.get? q = m.dmem.get? q
  hole : HoleKept m m'

/-- **The blocks `K` go to the caller and the blocks `R` are still to be freed**; the rest is as in `m1`. -/
def Left [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (mb : MachineData)
    (lines' : Nat → BitVec 64 × Nat) (K R : List (BitVec 64 × Nat)) (m1 m : MachineData) : Prop :=
  (∃ σ' own, CallKept rt S σ T pool wp tb cell sc 2456 blocks ps mb σ' lines' own m ∧ ∀ b ∈ R ++ K, b ∈ own) ∧ Same S σ T pool wp cell sc blocks ps mb K m1 m

end

public section

section
variable [Kraken.Labels] {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {mb : MachineData} {K : List (BitVec 64 × Nat)}
  {m m' m'' : MachineData}

theorem Same.refl : Same S σ T pool wp cell sc blocks ps mb K m m := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ h ↦ h⟩

theorem Same.trans (h : Same S σ T pool wp cell sc blocks ps mb K m m') (h' : Same S σ T pool wp cell sc blocks ps mb K m' m'') : Same S σ T pool wp cell sc blocks ps mb K m m'' :=
  ⟨(h.fr.trans h'.fr).mono rfl, h.own.trans h'.own, fun q hq ↦ (h'.ps q hq).trans (h.ps q hq), fun q h1 h2 ↦ (h'.still q h1 h2).trans (h.still q h1 h2), fun q h1 h2 ↦ h'.hole q h1 (h.hole q h1 h2)⟩

/-- A word of the frame. -/
theorem Same.word (h : Same S σ T pool wp cell sc blocks ps mb K m m') {o v : Nat} (ho : o + 8 ≤ 2528) (hw : WordAt m.dmem (slot mb 2456 o) 8 v) : WordAt m'.dmem (slot mb 2456 o) 8 v := h.fr.word rfl ho hw

omit [Kraken.Labels] in
theorem free_sym : "free" ∈ runtimeSyms := by decide +kernel

end

theorem ofNat_lt {v : Nat} (h : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem word_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := h.2 ▸ wordOf_lt_pow _ _ 8

theorem eq_zero {x : BitVec 64} {b : Bool} (ht : CmpOp.eq.apply .W64 x (BitVec.ofNat 64 0) = b) : b = decide (x.toNat = 0) := by
  rw [← ht]
  show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  exact Iff.rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {mb m1 : MachineData} {k : Nat}
  {lines' : Nat → BitVec 64 × Nat} {own K R : List (BitVec 64 × Nat)} {st : MachineState} {P : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps mb) (hAr : Args σ T pool wp tb cell sc blocks ps mb 64) (hg : ∀ i < 64, GotApart (off (off (rspOf mb) 8) i) 1) (hp : Placed code k) (hS : 2464 ≤ S)
include H hAr hg hp hS

/-- **A walk of this stretch** from a template with the GOT slot alone. At each leaf: no write but of the return address. -/
theorem walk {A : Cut2} {vs : List (BitVec 64)} {regs : List (Reg64 × Sym)} {words : List Write} {i ret : Nat} (hA : A = tmpl i regs words [] ret)
    (hk : CallKept rt S σ T pool wp tb cell sc 2456 blocks ps mb σ' lines' own st.data) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data))
    (hwords : ∀ w ∈ words, w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k (ghosts mb 2456 (vals vs)) st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data)).toNat)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (ghosts mb 2456 (vals vs)) st.data) k) lv)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k (ghosts mb 2456 (vals vs)) st.data) k st' →
      (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = 2464 → writesWithin lf.S lim = true → lim = [] ∨ lim = [(0, 0, 8)] →
        CallKept rt S σ T pool wp tb cell sc f' blocks ps mb σ' lines' own st'.data ∧ ((∀ b ∈ K, b ∈ own) → Same S σ T pool wp cell sc blocks ps mb K st.data st'.data)) → Eventually (step1 Host.exe) P st') lv) :
    Eventually (step1 Host.exe) P st := by
  have hrs : A.regions (ghosts mb 2456 (vals vs)) = frameReg mb 2456 64 :: [(gotAddr "free", 8)] := by subst hA; rfl
  have hrs' : ∀ r ∈ [(gotAddr "free", 8)], Seen S mb 64 st.data.dmem r := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact got_seen H hg hk free_sym
  have hpw : ([(gotAddr "free", 8)] : List (BitVec 64 × Nat)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  have hfm := frameReg_map H hAr hk (F := 2456) hS
  subst hA
  refine tmpl_walk (s0 := st) H hAr (F := 2456) hS hfm hp hw ⟨rfl, rfl, rfl⟩ hrs hrs' hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) hret (.refl _)
    (allOf_of_forall fun lf hlf st' hl _ ↦ mem_of_allOf cont hlf st' hl fun lim hsp ho hwr hlim ↦ ?_)
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact hk.rsp.trans (body_rsp 2456)
    · exact hregs p hp'
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · refine ⟨rfl, ?_⟩
      show WordAt _ (gotAddr "free" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact ((got_at hk).1 _ free_sym).1
    · exact hwords w hw'
  · obtain rfl := List.mem_singleton.mp hp'
    rfl
  · have hl' : ∀ p ∈ lim, p.1 = 0 ∧ p.2.2 + 40 ≤ 2456 := fun p hp' ↦ by
      rcases hlim with rfl | rfl
      · cases hp'
      · rw [List.mem_singleton.mp hp']
        exact ⟨rfl, by decide⟩
    obtain ⟨h1, h2, h3⟩ := tmpl_leaf H hAr hk (by decide) hS hrs hrs' hpw hl hsp ho hwr fun p hp' ↦ .inl (hl' p hp')
    have h4 : ∀ q, ¬ scratchRet mb S q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ h3 q hq fun p hp' h0 ↦ absurd (hl' p hp').1 h0
    refine ⟨h1, fun hK ↦ ⟨h2.mono (by rcases hlim with rfl | rfl <;> decide), fun b hb q hq ↦ h4 q (hk.own_stk H (hK b hb) hq), fun q hq ↦ h4 q fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩, fun q _ hq ↦ h4 q hq,
      fun q _ hn ↦ ?_⟩⟩
    by_cases hq : scratchRet mb S q
    · exact absurd hn (not_none_of_some (hk.stk_map H hq))
    · rw [h4 q hq]
      exact hn

omit hg hp hS in
/-- **A block is freed**, from the leaf `st1` of a walk that calls `free`. -/
theorem freed (hfree : FreeSpec rt Sr) (hSr : Sr + 2464 ≤ S) {b : BitVec 64 × Nat} (hn : (b :: R ++ K).Nodup) (hs : Same S σ T pool wp cell sc blocks ps mb K m1 st.data) (hm : ∀ x ∈ b :: R ++ K, x ∈ own) {i : Nat}
    (hk : CallKept rt S σ T pool wp tb cell sc 2464 blocks ps mb σ' lines' own st.data) (hpc : st.pc = Kraken.label! "free") (hret : retOf st.data = Host.addrOf (k + i)) (hdi : reg st.data .rdi = b.1) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + i) ∧ Left rt S σ T pool wp tb cell sc blocks ps mb lines' K R m1 st'.data ∧ ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) st := by
  have hsub : ∀ x ∈ R ++ K, x ∈ own.filter (· ≠ b) := fun x hx ↦ List.mem_filter.mpr ⟨hm x (List.mem_cons_of_mem _ hx), decide_eq_true fun e ↦ (List.nodup_cons.mp hn).1 (e ▸ hx)⟩
  refine free_step_all (F := 2456) H hAr hfree hSr (by decide) (by decide) hk (hm b List.mem_cons_self) hpc hdi fun st' σ'' h1 h2 h3 h4 h5 h6 h7 h8 ↦
    .done _ ⟨h1.trans hret, ⟨⟨σ'', _, h2, hsub⟩, hs.trans ⟨h4, h5.sub fun x hx ↦ hsub x (List.mem_append_right _ hx), h6, h7, h8⟩⟩, h3⟩

/-- **A block that is freed if its capacity is not `0`.** `keep`: registers that the code keeps. -/
theorem free_or_skip (hfree : FreeSpec rt Sr) (hSr : Sr + 2464 ≤ S) {n : Nat} {b : BitVec 64 × Nat} (hn : ((if n = 0 then [] else [b]) ++ R ++ K).Nodup)
    (h : Left rt S σ T pool wp tb cell sc blocks ps mb lines' K ((if n = 0 then [] else [b]) ++ R) m1 st.data)
    {A : Cut2} {vs : List (BitVec 64)} {regs : List (Reg64 × Sym)} {words : List Write} {i ret : Nat} (hA : A = tmpl i regs words [] ret) {cnd : Sym} {S0 S1 : SState}
    (hw : run code jt cuts A.i A.S = some [⟨[(.cmp .eq .W64 cnd (.lit 0), true)], S0, .at ret⟩, ⟨[(.cmp .eq .W64 cnd (.lit 0), false)], S1, .call "free" ret⟩]) (hpc : st.pc = Host.addrOf (k + i))
    (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data))
    (hwords : ∀ w ∈ words, w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k (ghosts mb 2456 (vals vs)) st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data)).toNat)
    (hc : (cnd.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data)).toNat = n) (r0 : S0.reg .rsp = some (.ptr 0 (8 : Nat))) (r1 : S1.reg .rsp = some (.ptr 0 (0 : Nat))) (w0 : writesWithin S0 [] = true)
    (w1 : writesWithin S1 [(0, 0, 8)] = true) {dv : Sym} (rd : S1.reg .rdi = some dv) (hd : dv.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data) = b.1) (keep : List (Reg64 × Sym))
    (hkp : ∀ p ∈ keep, calleeSaved p.1 = true ∧ S0.reg p.1 = some p.2 ∧ S1.reg p.1 = some p.2) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + ret) ∧ Left rt S σ T pool wp tb cell sc blocks ps mb lines' K R m1 st'.data ∧
      ∀ p ∈ keep, reg st'.data p.1 = p.2.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data)) st := by
  obtain ⟨⟨σ', own, hk, hm⟩, hs⟩ := h
  refine walk (K := K) (vs := vs) H hAr hg hp hS hA hk hw hpc hregs hwords ⟨trivial, by subst hA; rfl, trivial⟩ ⟨fun st1 hl hk1 ↦ ?_, fun st1 hl hk1 ↦ ?_, trivial⟩
  · have h0 := eq_zero hl.2.1.1
    have h0 : n = 0 := hc ▸ of_decide_eq_true h0.symm
    obtain ⟨h1, h2⟩ := hk1 (o := 8) (f' := 2456) [] r0 rfl w0 (.inl rfl)
    rw [h0] at hm
    exact .done _ ⟨hl.2.2, ⟨⟨σ', own, h1, hm⟩, hs.trans (h2 fun b hb ↦ hm b (List.mem_append_right _ hb))⟩, fun p hp' ↦ tmpl_reg (st := st) hl (hkp p hp').2.1⟩
  · have h0 := eq_zero hl.2.1.1
    have h0 : n ≠ 0 := fun e ↦ of_decide_eq_false h0.symm (hc.trans e)
    obtain ⟨h1, h2⟩ := hk1 (o := 0) (f' := 2464) [(0, 0, 8)] r1 rfl w1 (.inr rfl)
    rw [ite_eq_right h0] at hm hn
    exact (freed H hAr hfree hSr (b := b) hn (hs.trans (h2 fun b hb ↦ hm b (List.mem_append_right _ hb))) hm h1 hl.2.2.1 hl.2.2.2 ((tmpl_reg (st := st) hl rd).trans hd)).mono fun st' ⟨g1, g2, g3⟩ ↦
      ⟨g1, g2, fun p hp' ↦ (g3 _ (hkp p hp').1).trans (tmpl_reg (st := st) hl (hkp p hp').2.2)⟩

/-- **A block that is always freed.** -/
theorem free_one (hfree : FreeSpec rt Sr) (hSr : Sr + 2464 ≤ S) {b : BitVec 64 × Nat} (hn : (b :: R ++ K).Nodup) (h : Left rt S σ T pool wp tb cell sc blocks ps mb lines' K (b :: R) m1 st.data)
    {A : Cut2} {vs : List (BitVec 64)} {regs : List (Reg64 × Sym)} {words : List Write} {i ret : Nat} (hA : A = tmpl i regs words [] ret) {S1 : SState}
    (hw : run code jt cuts A.i A.S = some [⟨[], S1, .call "free" ret⟩]) (hpc : st.pc = Host.addrOf (k + i))
    (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data))
    (hwords : ∀ w ∈ words, w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k (ghosts mb 2456 (vals vs)) st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data)).toNat)
    (r1 : S1.reg .rsp = some (.ptr 0 (0 : Nat))) (w1 : writesWithin S1 [(0, 0, 8)] = true) {dv : Sym} (rd : S1.reg .rdi = some dv) (hd : dv.eval (A.envAt k (ghosts mb 2456 (vals vs)) st.data) = b.1) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + ret) ∧ Left rt S σ T pool wp tb cell sc blocks ps mb lines' K R m1 st'.data) st := by
  obtain ⟨⟨σ', own, hk, hm⟩, hs⟩ := h
  refine walk (K := K) (vs := vs) H hAr hg hp hS hA hk hw hpc hregs hwords ⟨by subst hA; rfl, trivial⟩ ⟨fun st1 hl hk1 ↦ ?_, trivial⟩
  obtain ⟨h1, h2⟩ := hk1 (o := 0) (f' := 2464) [(0, 0, 8)] r1 rfl w1 (.inr rfl)
  exact (freed H hAr hfree hSr (b := b) hn (hs.trans (h2 fun b hb ↦ hm b (List.mem_append_right _ hb))) hm h1 hl.2.2.1 hl.2.2.2 ((tmpl_reg (st := st) hl rd).trans hd)).mono fun st' ⟨g1, g2, _⟩ ↦ ⟨g1, g2⟩

end

#guard_axioms free_or_skip
#guard_axioms free_one

end

end ProverAsm.Bus.X64.Balance.BackWalks
