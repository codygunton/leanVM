module

public import ProverAsm.Witness.X64.FromCommitted.Head.Facts
public import ProverAsm.Witness.X64.FromCommitted.Head.Values
public import ProverX64V3Clmul.Runtime.Common

/-!
# `from_committed` up to the tasks: its edges and calls

`Ok.edge` is an edge between two of the cuts, `Ok.leaf` what a walk writes; `Ok.mallocEff` and `Ok.tlsEff` are what
the calls of `malloc` and `__tls_get_addr` do. `Slots` are the slots that a loop has filled.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Head

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.FromCommitted.Tail (Clean RtNow Rc frameAlign outLow not_unm out_of_own)
open ProverAsm.Witness.X64.BlockLanes.Into (tls0)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange own_or_unm)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add)

set_option Elab.async false

@[expose] public section

/-- A range that a walk from a cut with the regions `rs ++ t` may write. -/
def limOk (t : List (Nat × Nat)) (q : Nat × Nat × Nat) : Bool :=
  q == (0, 0, 224) || q == (10, 0, 1) || match t with
    | [p] => q == (11, 0, p.2)
    | _ => false

theorem limOk_spec {t : List (Nat × Nat)} {q : Nat × Nat × Nat} (h : limOk t q = true) :
    q = (0, 0, 224) ∨ q = (10, 0, 1) ∨ ∃ p, t = [p] ∧ q = (11, 0, p.2) := by
  unfold limOk at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · split at h
    · exact .inr (.inr ⟨_, rfl, beq_iff_eq.mp h⟩)
    · cases h

/-- An edge's check bounds the walk's writes. -/
theorem edge_within {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- **The first `n` slots at `sv`**: slot `j` at `102400 j` bytes in the extent `ext`, of `12800 · w` words. -/
def Slots (d : DataMem) (sv ext : BitVec 64) (w n : Nat) : Prop :=
  ∀ j < n, WordAt d (sv + BitVec.ofNat 64 (16 * j)) 8 (ext + BitVec.ofNat 64 (102400 * j)).toNat ∧
    WordAt d (sv + BitVec.ofNat 64 (16 * j + 8)) 8 (12800 * w)

theorem Slots.keep {d d' : DataMem} {sv ext : BitVec 64} {w n : Nat} (h : Slots d sv ext w n) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ o < 16 * n, ¬ W (sv + BitVec.ofNat 64 o)) : Slots d' sv ext w n := fun j hj ↦
  ⟨(h j hj).1.of_sameOutside hs fun i hi _ ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hW _ (by omega),
    (h j hj).2.of_sameOutside hs fun i hi _ ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hW _ (by omega)⟩

section
variable [Host] {k : Nat} {y : Ctx} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState} {t t' : List (Nat × Nat)}

/-- **What a walk writes**: clean bytes, and the window's. -/
theorem Ok.leaf (hy : Ok y) (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) (hAr : A.rs = rs ++ t)
    (hB : BaseG y g) (hm : Match (A.envAt k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (limOk t) = true) (hw : writesWithin S lim = true) :
    SameOutside st.data.dmem st1.data.dmem (fun a ↦ Clean y.x a ∨ ∃ p, t = [p] ∧ InRange (g p.1) p.2 a) :=
  NativeRustcX64.SameOutside.mono (hm.sameOutside_within hA.wf hw) fun _ h ↦ by
    rcases lim_cases hAr hB (fun q hq ↦ limOk_spec (List.all_eq_true.mp hl q hq)) h with h | ⟨-, h⟩ | h
    · exact .inl (hy.frameClean h).1
    · exact .inl (hy.x.itArea.clean h)
    · exact .inr h

theorem Ok.leaf0 (hy : Ok y) (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) (hAr : A.rs = rs)
    (hB : BaseG y g) (hm : Match (A.envAt k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (limOk []) = true) (hw : writesWithin S lim = true) :
    SameOutside st.data.dmem st1.data.dmem (Clean y.x) :=
  (hy.leaf hA (t := []) (by rw [hAr, List.append_nil]) hB hm hl hw).mono fun _ h ↦ h.elim id fun ⟨_, h, _⟩ ↦ by cases h

/-- **The dirty ranges grow** at an edge or a call. -/
theorem Ok.cov' (hy : Ok y) (hAr : A.rs = rs ++ t) (hBr : B.rs = rs ++ t') (hB : BaseG y g) {g' : Nat → BitVec 64}
    (hB' : BaseG y g') {d d' : MachineData} {lim : List (Nat × Nat × Nat)} (hl : lim.all (limOk t) = true)
    (hf : (0, 0, 224) ∈ B.dirty) (hit : (10, 0, 1) ∈ lim → (10, 0, 1) ∈ B.dirty)
    (hwin : ∀ p a, t = [p] → InRange (g p.1) p.2 a → y.x.Out a ∨ Unm y.x.m0 a) {a : BitVec 64}
    (h : InLim (A.envAt k g d) lim a ∨ Hx y g a) : InLim (B.envAt k g' d') B.dirty a ∨ Hx y g' a := by
  rcases h with h | h
  · rcases lim_cases hAr hB (fun q hq ↦ limOk_spec (List.all_eq_true.mp hl q hq)) h with h | ⟨h1, h⟩ | ⟨p, hp, h⟩
    · exact .inl (hy.cov hBr hf hB' h)
    · have hr : (B.envAt k g' d').regions[10]? = some (y.x.it, 1) := by
        show (B.regions g')[10]? = _
        rw [Cut.regions_get, hBr, ← hB'.2.2]; rfl
      have hn : NoWrap y.x.it 1 := hy.x.itArea.2.1
      unfold NoWrap at hn
      unfold InRange at h
      rw [BitVec.toNat_sub] at h
      have := a.isLt
      exact .inl ⟨_, hit h1, _, _, hr, by show y.x.it.toNat + 0 ≤ _; omega, by show _ < y.x.it.toNat + 1; omega⟩
    · exact .inr (hwin p a hp h)
  · exact .inr h

/-- **An edge between two cuts.** -/
theorem Ok.edge (hy : Ok y) (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) (hAr : A.rs = rs ++ t)
    (hBr : B.rs = rs ++ t') (hB : BaseG y g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 11 S lim = true) (hσ : ∀ j ∈ 47 :: List.range' 17 10, σ.lookup j = none)
    (hbd : B.bounds = [frameAlign, poolAlign]) (hl : (A.dirty ++ lim).all (limOk t) = true)
    (hf : (0, 0, 224) ∈ B.dirty) (hit : (10, 0, 1) ∈ A.dirty ++ lim → (10, 0, 1) ∈ B.dirty)
    (hwin : ∀ p a, t = [p] → InRange (g p.1) p.2 a → y.x.Out a ∨ Unm y.x.m0 a)
    (hfr : Fresh2 y.x.m0 st1.data y.x.Out B (gOf σ (A.envAt k g st.data)) 11)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st1.data) :
    At2 k y.x.m0 224 y.x.Out (Hx y) B P' (gOf σ (A.envAt k g st.data)) st1 (rtRel y.x.own) :=
  have hB' : BaseG y (gOf σ (A.envAt k g st.data)) := hB.next hσ
  hA.next hm hpc hok hfr hal (hy.bounds hBr hbd hB') (fun _ h ↦ hy.cov' hAr hBr hB hB' hl hf hit hwin h) hP

omit [Host] in
/-- No region is new. -/
theorem fresh0 {m0 d : MachineData} {Out : BitVec 64 → Prop} (hBr : B.rs = rs) : Fresh2 m0 d Out B g 11 :=
  fresh2_none (by rw [hBr]; exact Nat.le_refl _)

omit [Host] in
theorem noWin [Kraken.Labels] : ∀ p a, ([] : List (Nat × Nat)) = [p] → InRange (g p.1) p.2 a →
    y.x.Out a ∨ Unm y.x.m0 a := fun _ _ h ↦ by cases h

/-- A call keeps the regions' bases. -/
theorem BaseG.call (h : BaseG y g) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {d d2 : MachineData}
    (hσ : ∀ j ∈ 47 :: List.range' 17 10, σ.lookup j = none ∧ res.find? (fun q ↦ q.2 == j) = none) :
    BaseG y (gC σ res [] (A.envAt k g d) d2) := by
  have at' : ∀ j ∈ 47 :: List.range' 17 10, gC σ res [] (A.envAt k g d) d2 j = g j := fun j hj ↦ by
    unfold gC sv; rw [(hσ j hj).2, (hσ j hj).1]; rfl
  exact h.congr (fun j h1 h2 ↦ at' j (List.mem_cons_of_mem _ (List.mem_range'_1.mpr ⟨h1, by omega⟩)))
    (at' 47 List.mem_cons_self)

/-- RSP at a call: the frame's region. -/
theorem rsp_call (hAr : A.rs = rs) (hB : BaseG y g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hr : S.reg .rsp = some (.ptr 0 0)) : rspOf st1.data = y.x.fr := by
  rw [show rspOf st1.data = _ from hm.regs .rsp _ hr]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  show (((A.regions g)[0]?).map (·.1)).getD 0 = _
  rw [Cut.regions_get, hAr]
  exact hB.1

/-- **A failed allocation's leaf** reaches the stop entry. -/
theorem stop_leaf (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) (hAr : A.rs = rs)
    (hm : Match (A.envAt k g st.data) S st1.data) (hr : S.reg .rsp = some (.ptr 0 8)) {d : Nat}
    (hs : ∀ {st : MachineState}, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    (hpc : st1.pc = Host.addrOf (k + d)) : Eventually (step1 Host.exe) AtStop st1 :=
  hA.stop_leaf (b := g 17) (n := 232) (by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hAr]; rfl) (by decide) hm hr (fun _ ↦ hs) hpc

/-- **`malloc`** at a call from the frame. -/
theorem Ok.mallocEff (hy : Ok y) (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) (hAr : A.rs = rs)
    (hB : BaseG y g) (hm : Match (A.envAt k g st.data) S st1.data) (hr : rspOf st1.data = y.x.fr)
    {bs : List (BitVec 64 × Nat)} (hrt : RtNow y.x bs st1.data.dmem) :
    ∃ σ, RtPre y.x.rt y.x.S' σ st1.data ∧ (∀ {b : BitVec 64 × Nat}, b ∈ bs → ∀ p, InRange b.1 b.2 p →
        ¬ Rc y.x σ (fun _ ↦ False) st1.data p) ∧
      ∀ st2 : MachineState, (∃ σ', Allocated y.x.rt y.x.S' σ σ' st1.data st2.data (reg st2.data .rax)
          (reg st1.data .rdi).toNat (MallocAligned (reg st1.data .rdi).toNat) Host.refuses) →
        (∀ {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}, CallEff (A.envAt k g st.data) y.x.Out y.x.m0 B g' p []
          (Rc y.x σ (fun _ ↦ False) st1.data) st1.data st2.data (rtRel y.x.own)) ∧
        ((reg st2.data .rax = 0 ∧ RtNow y.x bs st2.data.dmem ∧ Host.refuses) ∨
          (reg st2.data .rax ≠ 0 ∧ MallocAligned (reg st1.data .rdi).toNat (reg st2.data .rax) ∧
            RtNow y.x ((reg st2.data .rax, (reg st1.data .rdi).toNat) :: bs) st2.data.dmem)) := by
  have hx := hy.x
  have hR := hy.regOk hAr hB
  have hk0 := hA.kept.trans (hm.kept_ro hA.wf)
  have hk1 := hx.keptOwn hk0.off hrt
  obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh, hthr⟩ := id hrt
  refine ⟨σ, hx.rtPre hr hk0.off hrtσ hown, fun hb p hp ↦ hx.blockNotRc hrtσ hlive hrt hr hb hp id,
    fun st2 hal ↦ ?_⟩
  obtain ⟨σ', hrp, hres⟩ := BlockLanes.Into.RtNow.malloc
    (x := ⟨y.x.m0, y.x.rt, y.x.S, y.x.S', y.x.σ0, y.x.depth, none⟩) hlive hown hborn hthr hk1 hh hal
  have ho := out_of_own hown
  refine ⟨CallEff.of_rt hrp hk0 ho.1 ho.2 (fun a h ↦ .inl (.inl (hx.calleeStack hr h))) (fun _ h ↦ h.elim)
    (fun r b n hb i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hb i hi)) (fun r b n hb i hi h ↦ ?_), ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hR r b n hb i hi
    rcases h with h | h | h
    · exact (hown _ h).elim (fun h ↦ h1 (.inl h)) (not_unm h2)
    · exact h3 (hx.calleeStack hr h)
    · exact h
  · exact hres.imp_right fun ⟨h0, _, hal, h⟩ ↦ ⟨h0, hal, h⟩

/-- **`__tls_get_addr`** at a call from the frame. -/
theorem Ok.tlsEff (hy : Ok y) (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) (hAr : A.rs = rs)
    (hB : BaseG y g) (hm : Match (A.envAt k g st.data) S st1.data) (hr : rspOf st1.data = y.x.fr)
    {bs : List (BitVec 64 × Nat)} (hrt : RtNow y.x bs st1.data.dmem) :
    ∃ σ, RtPre y.x.rt y.x.S' σ st1.data ∧ (∀ {b : BitVec 64 × Nat}, b ∈ bs → ∀ p, InRange b.1 b.2 p →
        ¬ Rc y.x σ (fun _ ↦ False) st1.data p) ∧
      ∀ (st2 : MachineState) (σ' : RtState), RtPost y.x.rt y.x.S' σ σ' (fun _ ↦ False) st1.data st2.data →
          σ'.live = σ.live → HoleKept st1.data st2.data →
        (∀ {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}, CallEff (A.envAt k g st.data) y.x.Out y.x.m0 B g' p []
          (Rc y.x σ (fun _ ↦ False) st1.data) st1.data st2.data (rtRel y.x.own)) ∧
        SameOutside st1.data.dmem st2.data.dmem (Rc y.x σ (fun _ ↦ False) st1.data) ∧
        RtNow y.x bs st2.data.dmem := by
  have hx := hy.x
  have hR := hy.regOk hAr hB
  have hk0 := hA.kept.trans (hm.kept_ro hA.wf)
  have hk1 := hx.keptOwn hk0.off hrt
  obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh, hthr⟩ := id hrt
  refine ⟨σ, hx.rtPre hr hk0.off hrtσ hown, fun hb p hp ↦ hx.blockNotRc hrtσ hlive hrt hr hb hp id,
    fun st2 σ' hrp hl hhk ↦ ?_⟩
  have ho := out_of_own hown
  refine ⟨CallEff.of_rt hrp hk0 ho.1 ho.2 (fun a h ↦ .inl (.inl (hx.calleeStack hr h))) (fun _ h ↦ h.elim)
    (fun r b n hb i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hb i hi)) (fun r b n hb i hi h ↦ ?_), hrp.frame, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hR r b n hb i hi
    rcases h with h | h | h
    · exact (hown _ h).elim (fun h ↦ h1 (.inl h)) (not_unm h2)
    · exact h3 (hx.calleeStack hr h)
    · exact h
  · exact Tramp.RtNow.of_rtPost (tls0 _ _) (tls0 _ _) hown hthr hk1 hh hhk hrp (fun _ h ↦ h) (fun _ h ↦ h.elim)
      (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (by rw [hl, hlive]) hborn

end

end

end ProverAsm.Witness.X64.FromCommitted.Head
