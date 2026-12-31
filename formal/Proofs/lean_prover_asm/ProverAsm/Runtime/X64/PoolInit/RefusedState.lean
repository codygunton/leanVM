module

public import ProverAsm.Runtime.X64.PoolInit.TurnAttr
public import ProverAsm.Runtime.X64.Eprint.Contract

/-!
# Between two calls after a refused thread (x86-64)

When the thread loop gets no thread, the closure of `POOL`'s setup drops what the turn holds, prints a message with `__eprint` and
aborts. The pool and the loop's words no longer matter there, and the code writes `OS_FUNCTIONS`, which no turn writes. So this stretch has
its own invariant.

- `EprintReady`: what `__eprint` finds in the image and in its statics, at the closure's entry;
- `Refused`: the run's frame and the blocks `Bs` that the stretch holds; `Refused.of_turn` gives it from a turn;
- `refused_walk`: the stretch's own instructions; `Refused.call`: a call with an effect `Eff`.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Eprint
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_postRel Frame.get_eq not_isNone_of_isSome scratch_iff)

@[expose] public section

/-- **What `__eprint` needs at the closure's entry `m`**: its statics are data memory, pairwise apart, none of the runtime's and off the
closure's stack; `stderr` is free, and the setup does not write it; the words that it reads are in the image, and the setup writes none of
them. The slot of `pthread_attr_destroy` is not `OS_FUNCTIONS`. -/
structure EprintReady [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) : Prop where
  statics : ∀ r ∈ eprintStatics tb, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2
  off : ∀ r ∈ eprintStatics tb, ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ¬ scratchRet m (Sc + 736) q
  apart : (eprintStatics tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  free : StderrFree m.dmem
  alone : ∀ q, InRange (addrOf stderrLabel) 24 q → ¬ VT Sc σ c P tb m q
  index : ReadOnly Sc σ c P tb m (addrOf idIndexLabel, 16) ∧ WordAt m.dmem (addrOf idIndexLabel + 8#64) 8 0
  indexOff : ∀ q, InRange (addrOf idIndexLabel) 16 q → ¬ InRange (addrOf hrkOsFunctions) 8 q
  words : ∀ w ∈ writerWords, ReadOnly Sc σ c P tb m (w.1, 8) ∧ WordAt m.dmem w.1 8 w.2.toNat ∧
    ∀ q, InRange w.1 8 q → ¬ InRegions (eprintStatics tb) q
  slot : ∀ q, InRange (gotAddr "pthread_attr_destroy") 8 q → ¬ InRange (addrOf hrkOsFunctions) 8 q

/-- What the run may write until the abort: what the loop may write, and `OS_FUNCTIONS`. -/
def VR [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (q : BitVec 64) : Prop :=
  VT Sc σ c P tb m q ∨ InRange (addrOf hrkOsFunctions) 8 q

/-- **Between two calls after a refusal** that holds the blocks `Bs`, the other live blocks `R`. -/
structure Refused [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (σ1 : RtState)
    (Bs R : List Topo.Blk) (d : MachineData) : Prop where
  df : d.df = false
  fr : Fr rt σ σ1 (VR Sc σ c P tb m) m d
  live : σ1.live.Perm (Bs ++ R)
  new : ∀ q, InBlks Bs q → σ.own q ∨ (m.dmem.get? q).isNone

/-- What a walk of this stretch changes: the frame below the return address, and the regions `Us`. -/
def RefusedW (m : MachineData) (Us : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := InRange (fb m) 736 q ∨ InBlks Us q

/-- A walk's writes are in the frame below the return address, or in region `j + 1` of size `sz[j]`. -/
def refusedOk (sz : List Nat) (ws : List Write) : Bool :=
  ws.all fun w ↦ if w.r = 0 then decide (w.off + w.n ≤ 736) else match sz[w.r - 1]? with
    | some s => decide (w.off + w.n ≤ s)
    | none => false

end

public section

variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ σ1 σ2 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m d d' : MachineData} {Bs R Us take give B : List Topo.Blk} {G W : BitVec 64 → Prop}
  {env : Env} {Rs : List (BitVec 64 × Nat)} {Sy : SState}

/-- `OS_FUNCTIONS` is one of the statics. -/
theorem os_static : (addrOf hrkOsFunctions, 8) ∈ eprintStatics tb := by simp [eprintStatics]

/-- A byte of a static is data memory, none of the runtime's and off the stack. -/
theorem EprintReady.mine (he : EprintReady Sc σ c P tb m) {r : BitVec 64 × Nat} (hr : r ∈ eprintStatics tb) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m (Sc + 736) q :=
  ⟨mapped_inRange (he.statics r hr).1 hq, he.off r hr q hq⟩

omit [Kraken.Labels] in
theorem fb736 {q : BitVec 64} (hq : InRange (fb m) 736 q) : InRange (fb m) 744 q := Nat.lt_trans hq (by decide)

/-- A byte the run got is neither on the stack nor in `OS_FUNCTIONS`. -/
theorem got_off (h : ClosurePre rt Sc σ c P T m) (he : EprintReady Sc σ c P tb m) {q : BitVec 64}
    (hn : σ.own q ∨ (m.dmem.get? q).isNone) : ¬ scratchRet m (Sc + 736) q ∧ ¬ InRange (addrOf hrkOsFunctions) 8 q :=
  ⟨fun hq ↦ hn.elim (stack_mine h.rtp hq).2 (not_isNone_of_isSome (stack_mine h.rtp hq).1),
    fun hq ↦ have h1 := he.mine os_static hq; hn.elim h1.2.1 (not_isNone_of_isSome h1.1)⟩

/-- **A turn is such a state.** -/
theorem Refused.of_turn (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) : Refused rt Sc σ c P tb m σ1 Bs R d :=
  ⟨hi.df, hi.fr.mono (fun _ h ↦ .inl h) fun _ h ↦ h, hi.live, fun q hq ↦ (hi.blk q hq).1.1⟩

/-- The runtime owns no byte of the held blocks. -/
theorem Refused.own (hi : Refused rt Sc σ c P tb m σ1 Bs R d) {q : BitVec 64} (hq : InBlks Bs q) : ¬ σ1.own q := by
  obtain ⟨b, hb, hq⟩ := hq
  obtain ⟨t, ht, rfl⟩ := exists_of_inRange hq
  exact hi.fr.2.2.1.1 b (hi.live.mem_iff.2 (List.mem_append_left _ hb)) t ht

/-- The held blocks are data memory and do not wrap around. -/
theorem Refused.sized (hi : Refused rt Sc σ c P tb m σ1 Bs R d) {b : Topo.Blk} (hb : b ∈ Bs) :
    Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := by
  have h1 := hi.fr.2.2.1.2.2 b (hi.live.mem_iff.2 (List.mem_append_left _ hb))
  exact ⟨h1.1, h1.2.1⟩

/-- The held blocks are pairwise apart. -/
theorem Refused.apart (hi : Refused rt Sc σ c P tb m σ1 Bs R d) : Bs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
  have hd : σ1.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hi.fr.2.2.1.2.1
  exact (List.pairwise_append.1 ((hi.live.pairwise_iff fun h ↦ Or.symm h).1 hd)).1

/-- A byte that was the caller's and data memory at the entry still is. -/
theorem Refused.mine (hi : Refused rt Sc σ c P tb m σ1 Bs R d) {q : BitVec 64} (h1 : (m.dmem.get? q).isSome) (h2 : ¬ σ.own q) :
    (d.dmem.get? q).isSome ∧ ¬ σ1.own q := ⟨hi.fr.off q h2 h1, frame_own hi.fr h1 h2⟩

/-- **A byte that the run may not write** is as at the closure's entry. -/
theorem Refused.keep (hi : Refused rt Sc σ c P tb m σ1 Bs R d) {q : BitVec 64} (h1 : (m.dmem.get? q).isSome)
    (hv : ¬ VR Sc σ c P tb m q) : d.dmem.get? q = m.dmem.get? q :=
  hi.fr.get_eq (fun h ↦ hv (.inl (.inl (.inr (.inr (.inl h)))))) hv id h1

/-- Read-only bytes off `OS_FUNCTIONS` are as at the closure's entry. -/
theorem Refused.ro_keep (hi : Refused rt Sc σ c P tb m σ1 Bs R d) {r : BitVec 64 × Nat} (hr : ReadOnly Sc σ c P tb m r)
    (ho : ∀ q, InRange r.1 r.2 q → ¬ InRange (addrOf hrkOsFunctions) 8 q) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    d.dmem.get? q = m.dmem.get? q :=
  hi.keep (mapped_inRange hr.2.2.1 hq) fun hv ↦ hv.elim (hr.2.2.2 q hq).1 (ho q hq)

/-- A word of them. -/
theorem Refused.ro_word (hi : Refused rt Sc σ c P tb m σ1 Bs R d) {a : BitVec 64} {n v : Nat} (hr : ReadOnly Sc σ c P tb m (a, n))
    (ho : ∀ q, InRange a n q → ¬ InRange (addrOf hrkOsFunctions) 8 q) (hw : WordAt m.dmem a n v) : WordAt d.dmem a n v :=
  hw.of_agree fun t ht ↦ hi.ro_keep hr ho (inRange_ofNat ht (by
    have h1 : a.toNat + n ≤ 2 ^ 64 := hr.2.1
    omega))

/-- **The environment of a walk** of this stretch is well formed: region `0` the frame, then `Us`, each a held block or `OS_FUNCTIONS`,
then the read-only `Rs`. -/
theorem Refused.wf (h : ClosurePre rt Sc σ c P T m) (he : EprintReady Sc σ c P tb m) (hi : Refused rt Sc σ c P tb m σ1 Bs R d)
    (hr : env.regions = ((fb m, 744) :: Us) ++ Rs) (hd : env.mem0 = d.dmem)
    (hro : ∀ r, r ∉ env.roRegions → r < Us.length + 1 + Rs.length → r < Us.length + 1)
    (hU : ∀ b ∈ Us, (b ∈ Bs ∨ b = (addrOf hrkOsFunctions, 8)) ∧ 0 < b.2) (hUU : Us.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hR : ∀ r ∈ Rs, ReadOnly Sc σ c P tb m r ∧ ∀ q, InRange r.1 r.2 q → ¬ InRange (addrOf hrkOsFunctions) 8 q) : env.WFRo := by
  have hos := he.statics _ os_static
  have hsz : ∀ b ∈ Us, NoWrap b.1 b.2 ∧ Mapped d.dmem b.1 b.2 := fun b hb ↦ by
    rcases (hU b hb).1 with h1 | rfl
    · exact (hi.sized h1).symm
    · refine ⟨hos.2.1, fun t ht ↦ ?_⟩
      have h2 := he.mine os_static (inRange_ofNat ht (Nat.lt_trans ht (show 8 < 2 ^ 64 by decide)))
      exact (hi.mine h2.1 h2.2.1).1
  have hoff : ∀ b ∈ Us, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m (Sc + 736) q ∧ VR Sc σ c P tb m q := fun b hb q hq ↦ by
    rcases (hU b hb).1 with h1 | rfl
    · have h2 := hi.new q ⟨b, h1, hq⟩
      exact ⟨(got_off h he h2).1, .inl (.inl (.inr (.inr h2)))⟩
    · exact ⟨(he.mine os_static hq).2.2, .inr hq⟩
  refine wfro_split hr (fun r h1 h2 ↦ ?_) (fun x hx ↦ ?_) ?_ fun x hx y hy ↦ ?_
  · rw [List.length_append, List.length_cons] at h2
    rw [List.length_cons]
    exact hro r h1 h2
  · rw [hd]
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨fb_noWrap h.rtp, fb_mapped h.rtp hi.fr.off⟩
      · exact hsz x hx
    · have hx' := (hR x hx).1
      refine ⟨hx'.2.1, fun t ht ↦ ?_⟩
      have hq : InRange x.1 x.2 (x.1 + BitVec.ofNat 64 t) := inRange_ofNat ht (by
        have h1 : x.1.toNat + x.2 ≤ 2 ^ 64 := hx'.2.1
        omega)
      rw [hi.ro_keep hx' (hR x hx).2 hq]
      exact mapped_inRange hx'.2.2.1 hq
  · refine List.pairwise_cons.2 ⟨fun b hb ↦ ?_, hUU⟩
    exact apart_of_inRange (show 0 < 744 by decide) (hU b hb).2 (fb_noWrap h.rtp) (hsz b hb).1 fun q hq hq' ↦
      (hoff b hb q hq').1 (fb_sr0 h.rtp hq)
  · obtain ⟨hy', ho⟩ := hR y hy
    rcases List.mem_cons.1 hx with rfl | hx
    · exact apart_of_inRange (show 0 < 744 by decide) hy'.1 (fb_noWrap h.rtp) hy'.2.1 fun q hq hq' ↦
        (hy'.2.2.2 q hq').2 (fb_sr0 h.rtp hq)
    · exact apart_of_inRange (hU x hx).2 hy'.1 (hsz x hx).1 hy'.2.1 fun q hq hq' ↦
        (hoff x hx q hq).2.elim (hy'.2.2.2 q hq').1 (ho q hq')

/-- **What a walk of this stretch changes.** -/
theorem refused_same (hwf : env.WFRo) (he : env.regions = ((fb m, 744) :: Us) ++ Rs)
    (hd : env.mem0 = d.dmem) (hm : Match env Sy d') {sz : List Nat} (hsz : Us.map (·.2) = sz)
    (hok : refusedOk sz Sy.mem = true) : SameOutside d.dmem d'.dmem (RefusedW m Us) := by
  intro q hq
  rw [← hd]
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, s, hb, h1, h2⟩ ↦ hq ?_
  have hk := List.all_eq_true.mp hok w hw
  have hq64 := q.isLt
  by_cases h0 : w.r = 0
  · rw [he, h0] at hb
    simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [h0, ↓reduceIte, decide_eq_true_eq] at hk
    refine .inl ?_
    show (q - fb m).toNat < 736
    rw [BitVec.toNat_sub]
    omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [he, hj, List.cons_append, Nat.succ_eq_add_one, List.getElem?_cons_succ] at hb
    rw [ite_eq_right h0, hj, Nat.succ_eq_add_one, Nat.add_sub_cancel, ← hsz, List.getElem?_map] at hk
    cases hu : Us[j]? with
    | none =>
      rw [hu] at hk
      simp at hk
    | some u =>
      rw [hu] at hk
      simp only [Option.map_some, decide_eq_true_eq] at hk
      obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hu
      rw [List.getElem?_append_left hl, hu, Option.some.injEq] at hb
      subst hb
      refine .inr ⟨_, List.mem_of_getElem? hu, ?_⟩
      have hk' : w.off + w.n ≤ s := hk
      show (q - b).toNat < s
      rw [BitVec.toNat_sub]
      omega

/-- **The state after the stretch's own instructions.** -/
theorem Refused.step (h : ClosurePre rt Sc σ c P T m) (he : EprintReady Sc σ c P tb m) (hi : Refused rt Sc σ c P tb m σ1 Bs R d)
    (hk : Kept d.dmem d'.dmem) (hw : SameOutside d.dmem d'.dmem (RefusedW m Us))
    (hU : ∀ b ∈ Us, b ∈ Bs ∨ b = (addrOf hrkOsFunctions, 8)) (hdf : d'.df = false) : Refused rt Sc σ c P tb m σ1 Bs R d' := by
  have hos := he.statics _ os_static
  refine ⟨hdf, frame_step hi.fr hk hw (fun q hq ↦ ?_) fun l hl j hj hq ↦ ?_, hi.live, hi.new⟩
  · rcases hq with hq | ⟨b, hb, hq⟩
    · have h1 := stack_mine h.rtp (fb_sr0 h.rtp (fb736 hq))
      refine ⟨.inl (.inl (.inl (fb_s h.rtp (o := 0) (n := 736) (by decide) (by decide) (by rw [BitVec.add_zero]; exact hq)))), ?_⟩
      exact frame_own hi.fr h1.1 h1.2
    · rcases hU b hb with h1 | rfl
      · exact ⟨.inl (.inl (.inr (.inr (hi.new q ⟨b, h1, hq⟩)))), hi.own ⟨b, h1, hq⟩⟩
      · have h1 := he.mine os_static hq
        exact ⟨.inr hq, frame_own hi.fr h1.1 h1.2.1⟩
  · have hg := got_mine h.rtp hl (inRange_ofNat hj (Nat.lt_trans hj (by decide)))
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact hg.2.2 (fb_sr0 h.rtp (fb736 hq))
    · rcases hU b hb with h1 | rfl
      · exact (hi.new _ ⟨b, h1, hq⟩).elim hg.2.1 (not_isNone_of_isSome hg.1)
      · exact hos.2.2 l hl j hj hq

/-- **A held block that is none of the walk's regions** is as it was. -/
theorem Refused.blk_same (h : ClosurePre rt Sc σ c P T m) (he : EprintReady Sc σ c P tb m) (hi : Refused rt Sc σ c P tb m σ1 Bs R d)
    (hw : SameOutside d.dmem d'.dmem (RefusedW m Us)) {q : BitVec 64} (hq : InBlks Bs q) (hU : ¬ InBlks Us q) :
    d'.dmem.get? q = d.dmem.get? q :=
  hw q fun hc ↦ hc.elim (fun hc ↦ (got_off h he (hi.new q hq)).1 (fb_sr0 h.rtp (fb736 hc))) hU

/-! ## Calls -/

/-- **The entry of a call** that takes the blocks `take`. -/
theorem Refused.entry (h : ClosurePre rt Sc σ c P T m) (he : EprintReady Sc σ c P tb m)
    (hi : Refused rt Sc σ c P tb m σ1 (take ++ B) R d) (hr : rspOf d = fb m) : CallOk rt Sc σ1 take d := by
  refine ⟨⟨rtPre_below h.rtp hi.fr hr (Nat.le_refl _), hi.df, ?_⟩, ⟨B ++ R, by rw [← List.append_assoc]; exact hi.live⟩,
    fun q ⟨b, hb, hin⟩ hc ↦ (got_off h he (hi.new q ⟨b, List.mem_append_left _ hb, hin⟩)).1 (call_stack_sub h hr hc)⟩
  have h1 := h.rtp.1.1
  have h2 := h.al
  rw [hr, fb_toNat h.rtp]
  omega

/-- **The state across a call** entered at the frame's base, which takes the blocks `take` and gives `give`, and writes the frame only in
`G`: the frame's other bytes and the other blocks are as they were. -/
theorem Refused.call (h : ClosurePre rt Sc σ c P T m) (hq : EprintReady Sc σ c P tb m)
    (hi : Refused rt Sc σ c P tb m σ1 (take ++ B) R d) (hr : rspOf d = fb m) (he : Eff rt Sc σ1 σ2 G take give d d')
    (hG : ∀ q, G q → InRange (fb m) 736 q) (hB : ∀ q, InBlks B q → ¬ InBlks take q) :
    (∃ R', Refused rt Sc σ c P tb m σ2 (give ++ B) R' d') ∧
      (∀ q, InRange (fb m) 744 q → ¬ G q → d'.dmem.get? q = d.dmem.get? q) ∧
      ∀ q, InBlks B q → d'.dmem.get? q = d.dmem.get? q := by
  have h1 := h.rtp.1.1
  obtain ⟨lk, hlk⟩ := he.live (B ++ R) (by rw [← List.append_assoc]; exact hi.live)
  have htk : ∀ q, InBlks take q → σ.own q ∨ (m.dmem.get? q).isNone := fun q ⟨b, hb, hq⟩ ↦
    hi.new q ⟨b, List.mem_append_left _ hb, hq⟩
  have hzone : ∀ q, Zone σ1 take d q → σ.own q ∨ (m.dmem.get? q).isNone := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact frame_new hi.fr hq
    · exact Fr.none hi.fr hq
    · exact htk q hq
  have hsc : ∀ q, scratch d Sc q → scratch m (Sc + 736) q ∧ q.toNat < (rspOf m).toNat - 736 := fun q hq ↦ by
    rw [scratch_iff (by rw [hr, fb_toNat h.rtp]; omega), hr, fb_toNat h.rtp] at hq
    exact ⟨(s_iff h.rtp).2 (by omega), hq.2⟩
  have hfs : ∀ q, InRange (fb m) 736 q → scratch m (Sc + 736) q := fun q hq ↦
    fb_s h.rtp (o := 0) (n := 736) (by decide) (by decide) (by rw [BitVec.add_zero]; exact hq)
  refine ⟨⟨lk ++ R, he.df, ?_, ?_, fun q ⟨b, hb, hin⟩ ↦ ?_⟩, fun q hin hg ↦ ?_, fun q hin ↦ ?_⟩
  · refine frame_callRel hi.fr he.post htk (fun q hq ↦ hzone q (he.own q hq)) fun q hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact .inl (.inl (.inl (hsc q hq).1))
    · exact .inl (.inl (.inl (hfs q (hG q hq))))
    · exact .inl (.inl (.inr (.inr (htk q hq))))
  · refine hlk.trans ?_
    rw [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  · rcases List.mem_append.mp hb with hb | hb
    · exact hzone q (he.fresh b hb q hin)
    · exact hi.new q ⟨b, List.mem_append_right _ hb, hin⟩
  · have hs := stack_mine h.rtp (fb_sr0 h.rtp hin)
    have h2 := hi.mine hs.1 hs.2
    refine Eff.keep he h2.1 h2.2 (fun hc ↦ ?_) hg fun hc ↦ (htk q hc).elim hs.2 (not_isNone_of_isSome hs.1)
    have h3 := (fb_in h.rtp (o := 0) (n := 744) (by decide) (by decide)).1 (by rw [BitVec.add_zero]; exact hin)
    have h4 := (hsc q hc).2
    omega
  · obtain ⟨b, hb, hq'⟩ := hin
    have hn := hi.new q ⟨b, List.mem_append_right _ hb, hq'⟩
    have hoff := (got_off h hq hn).1
    refine Eff.keep he ?_ (hi.own ⟨b, List.mem_append_right _ hb, hq'⟩) (fun hc ↦ hoff ((sr_iff h.rtp).2 (by
      have := (s_iff h.rtp).1 (hsc q hc).1
      omega))) (fun hg ↦ hoff (fb_sr0 h.rtp (fb736 (hG q hg)))) (hB q ⟨b, hb, hq'⟩)
    exact mapped_inRange (hi.sized (List.mem_append_right _ hb)).1 hq'

end

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb : BitVec 64} {T : Nat} {m : MachineData}
  {Bs R Us : List Topo.Blk} {Rs : List (BitVec 64 × Nat)}

/-- **One walk of this stretch.** -/
theorem refused_walk (hp : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k)
    (h : ClosurePre rt Sc σ c P T m) (he : EprintReady Sc σ c P tb m) {st : MachineState} {j : Nat} (hpc : st.pc = Host.addrOf (k + j))
    (hi : Refused rt Sc σ c P tb m σ1 Bs R st.data) {cuts : List Nat} {S : SState} {lv : List Leaf}
    (hw : run ProverX64V3Clmul.Pool.ParallelPoolClosure02.code ProverX64V3Clmul.Pool.ParallelPoolClosure02.jumpTargets cuts j S = some lv)
    {env : Env} (hr : env.regions = ((fb m, 744) :: Us) ++ Rs) (hd : env.mem0 = st.data.dmem)
    (hro : ∀ r, r ∉ env.roRegions → r < Us.length + 1 + Rs.length → r < Us.length + 1)
    (hU : ∀ b ∈ Us, (b ∈ Bs ∨ b = (addrOf hrkOsFunctions, 8)) ∧ 0 < b.2) (hUU : Us.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hR : ∀ r ∈ Rs, ReadOnly Sc σ c P tb m r ∧ ∀ q, InRange r.1 r.2 q → ¬ InRange (addrOf hrkOsFunctions) 8 q)
    (hm : Match env S st.data) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {sz : List Nat} (hsz : Us.map (·.2) = sz)
    (hok : ∀ lf ∈ lv, refusedOk sz lf.S.mem = true) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ Refused rt Sc σ c P tb m σ1 Bs R st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (RefusedW m Us)) st := by
  have hwf : env.WFRo := hi.wf h he hr hd hro hU hUU hR
  refine (walk_df hp hw hwf hret hpc hm).mono fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  have hso := refused_same hwf hr hd hh.1 hsz (hok lf hlf)
  exact ⟨lf, hlf, hh, hi.step h he (by rw [← hd]; exact hh.1.kept_ro hwf) hso (fun b hb ↦ (hU b hb).1) (hdf.trans hi.df), hso⟩

end

#guard_axioms Refused.call
#guard_axioms refused_walk

end ProverAsm.Runtime.X64.PoolInit
