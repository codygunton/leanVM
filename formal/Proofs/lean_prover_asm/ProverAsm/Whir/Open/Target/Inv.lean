module

public import ProverAsm.Whir.Open.Target.Kit
public import ProverAsm.Whir.Open.Calls.Malloc
public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverAsm.Whir.Rec.Kit.FrameWalk
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# What holds between two steps of the opening's body before the dispatch

`Hold`: the cut; the transcript with the sponge `s`; the blocks that the call took, held and unchanged; and words of the frame. `Hold.step`: after a step that writes only the ranges `L` of the frame and blocks of its
own. `got_walk`: a walk from a template with the frame, a GOT slot and other regions; `frame_leaf'`: its leaf, where it writes only the frame.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Between two steps.** `f`: RSP below the entry's; `s`: the sponge; `ws`: words of the frame. -/
structure Hold [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (f : Nat) (σ' : RtState)
    (own : List (BitVec 64 × Nat)) (s : Sponge) (ws : List (Nat × Nat)) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' sc.lines own m
  state : ProverStateAt m.dmem a.ps s a.proof a.openings a.psBufs
  taken : ∀ b ∈ a.owned ++ a.psBufs.blocks, b ∈ own
  same : ∀ b ∈ a.owned, ∀ q, InRange b.1 b.2 q → m.dmem.get? q = m0.dmem.get? q
  words : ∀ w ∈ ws, OfrWord m0 w.1 w.2 m

/-- The ranges `L` have none of the words `ws`. -/
def clearAll (L : List (Nat × Nat)) (ws : List (Nat × Nat)) : Bool := (ws.map (·.1)).all fun o ↦ clear L o && Nat.ble (o + 8) (openFrame + 24)

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {f f' : Nat}
  {m0 m m' : MachineData} {own own' : List (BitVec 64 × Nat)} {s s' : Sponge} {ws ws' : List (Nat × Nat)} {L : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks

omit [Kraken.Labels] in
/-- The words out of `L` stay. -/
theorem words_keep (h : ∀ w ∈ ws, OfrWord m0 w.1 w.2 m) (hfr : FrSame m0 openFrame (openFrame + 8 + 16) L m.dmem m'.dmem) (hs : ∀ w ∈ ws', w ∈ ws) (hc : clearAll L ws' = true) : ∀ w ∈ ws', OfrWord m0 w.1 w.2 m' := fun w hw ↦ by
  have := List.all_eq_true.mp hc w.1 (List.mem_map.mpr ⟨w, hw, rfl⟩)
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  exact hfr.word this.1 this.2 (h w (hs w hw))

/-- **After a step** that leaves the `ProverState` and the call's blocks. -/
theorem Hold.step (h : Hold rt S σ T pool wp tb cell sc a m0 f σ' own s ws m) (hk : CallKept rt S σ T pool wp tb cell sc f' taken a.ps m0 σ'' sc.lines own' m') (ht : ∀ b ∈ taken, b ∈ own')
    (hfr : FrSame m0 openFrame (openFrame + 8 + 16) L m.dmem m'.dmem) (ho : OwnSame taken m.dmem m'.dmem) (hps : ∀ q, InRange a.ps proverStateBytes q → m'.dmem.get? q = m.dmem.get? q)
    (hs : ∀ w ∈ ws', w ∈ ws) (hc : clearAll L ws' = true) : Hold rt S σ T pool wp tb cell sc a m0 f' σ'' own' s ws' m' :=
  ⟨hk, Eqs.proverState (fun _ hi ↦ hps _ (inRange_lt' hi)) ho (fun _ hx ↦ List.mem_append_right _ hx) h.state, ht, fun b hb q hq ↦ (ho b (List.mem_append_left _ hb) q hq).trans (h.same b hb q hq),
    words_keep h.words hfr hs hc⟩

/-- **The same with a new sponge**: the step gives the state's bytes, and leaves the rest of the `ProverState`. -/
theorem Hold.draw (h : Hold rt S σ T pool wp tb cell sc a m0 f σ' own s ws m) (hk : CallKept rt S σ T pool wp tb cell sc f' taken a.ps m0 σ'' sc.lines own' m') (ht : ∀ b ∈ taken, b ∈ own')
    (hfr : FrSame m0 openFrame (openFrame + 8 + 16) L m.dmem m'.dmem) (ho : OwnSame taken m.dmem m'.dmem) (hst : Statement.Transcript.X64.StateAt m'.dmem a.ps s')
    (hps : Eqs m.dmem m'.dmem (off a.ps 240) 48) (hs : ∀ w ∈ ws', w ∈ ws) (hc : clearAll L ws' = true) : Hold rt S σ T pool wp tb cell sc a m0 f' σ'' own' s' ws' m' := by
  refine ⟨hk, ?_, ht, fun b hb q hq ↦ (ho b (List.mem_append_left _ hb) q hq).trans (h.same b hb q hq), words_keep h.words hfr hs hc⟩
  have tail : ∀ {o n : Nat}, 240 ≤ o → o + n ≤ 288 → Eqs m.dmem m'.dmem (off a.ps o) n := fun {o n} h1 h2 i hi ↦ by
    have := hps (o - 240 + i) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 240 + (o - 240 + i) = o + i by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h.state
  have held : ∀ {q : BitVec 64} {cap n : Nat}, (q, cap) ∈ a.psBufs.proof :: (a.psBufs.openings.1, 24 * a.psBufs.openings.2) :: a.psBufs.each → n ≤ cap → Held taken q n := fun {q cap n} hm hn ↦ by
    by_cases h0 : n = 0
    · exact .inl h0
    · exact .inr ⟨(q, cap), List.mem_append_right _ (List.mem_filter.mpr ⟨hm, decide_eq_true (by show 0 < cap; omega)⟩), rfl, hn⟩
  have hv := Eqs.ofOwn ho (held (n := 24 * a.openings.length) (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.mul_le_mul_left 24 h5))
  refine ⟨hst, (tail (by decide) (by decide)).vecBytes (Eqs.ofOwn ho (held List.mem_cons_self h1.2.2.2.1)) h1, (tail (by decide) (by decide)).usize h2,
    (tail (by decide) (by decide)).usize h3, (tail (by decide) (by decide)).usize h4, h5, h6, h7, h8, h9, h10, fun i hi hi' ↦ ?_⟩
  have hx := h11 i hi hi'
  exact (hv.sub (by show 24 * i + 24 ≤ 24 * a.openings.length; have : i < a.openings.length := hi; omega)).vecBytes (Eqs.ofOwn ho (held (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hx.2.2.2.1)) hx

/-- One word more. -/
theorem Hold.word (h : Hold rt S σ T pool wp tb cell sc a m0 f σ' own s ws m) {o v : Nat} (hw : OfrWord m0 o v m) : Hold rt S σ T pool wp tb cell sc a m0 f σ' own s ((o, v) :: ws) m :=
  ⟨h.kept, h.state, h.taken, h.same, fun w hw' ↦ (List.mem_cons.mp hw').elim (fun e ↦ e ▸ hw) (h.words w)⟩

/-- Fewer words. -/
theorem Hold.sub (h : Hold rt S σ T pool wp tb cell sc a m0 f σ' own s ws m) (hs : ∀ w ∈ ws', w ∈ ws) : Hold rt S σ T pool wp tb cell sc a m0 f σ' own s ws' m :=
  ⟨h.kept, h.state, h.taken, h.same, fun w hw ↦ h.words w (hs w hw)⟩

section
variable (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 16)
include H hAr

/-- **The `ProverState`**, for a template. -/
theorem ps_seen (h : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' sc.lines own m) {k : Nat} (hk : k ≤ 288) (h0 : 0 < k) : Seen S m0 16 m.dmem (a.ps, k) := by
  have hw : a.ps.toNat + 288 ≤ 2 ^ 64 := (H.regs _ List.mem_cons_self).1.1
  have up : ∀ q, InRange a.ps k q → InRange a.ps proverStateBytes q := fun q hq ↦ Nat.lt_of_lt_of_le hq hk
  refine ⟨h0, by show a.ps.toNat + k ≤ _; omega, fun i hi ↦ ?_, fun q hq hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, up q hq⟩, fun i hi hq ↦ (hAr.still i hi).2.2 ⟨_, List.mem_cons_self, up _ hq⟩⟩
  have hq := up _ (inRange_lt' (a := a.ps) hi)
  have hr := H.ps_rt hq
  cases hg : m.dmem.get? (a.ps + BitVec.ofNat 64 i) with
  | some _ => rfl
  | none => exact ((h.back (.inr (.inl (by rw [hg]; rfl)))).elim hr.2 fun ⟨r, hr', hin⟩ ↦ H.ps_blocks hq ⟨r, hr', hin⟩).elim

omit hAr in
/-- A GOT slot is apart from the `ProverState`. -/
theorem got_ps_apart (h : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' sc.lines own m) {l : Label} (hl : l ∈ runtimeSyms) {k : Nat} (hk : k ≤ 288) (h0 : 0 < k) : Apart (gotAddr l) 8 a.ps k := by
  have hw : a.ps.toNat + 288 ≤ 2 ^ 64 := (H.regs _ List.mem_cons_self).1.1
  refine Fragment.apart_of_disjoint (by decide) h0 ((got_at h).1 l hl).2.1 (by show a.ps.toNat + k ≤ _; omega) fun q hq hq' ↦ ?_
  have := (H.regs _ List.mem_cons_self).2.2 l hl _ hq
  rw [eq_add_off] at this
  exact this (Nat.lt_of_lt_of_le hq' hk)

end

/-- A place of the frame at a multiple of 16 is aligned. -/
theorem al_ok (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hS : openFrame + 8 ≤ S) {o : Nat} (ho : o % 16 = 0) (h1 : o ≤ openFrame) :
    (slot m0 openFrame o &&& 15#64).toNat < 1 := by
  have h2 := H.align
  have h3 := H.rsp
  have h4 : (slot m0 openFrame o).toNat = (rspOf m0).toNat - openFrame + o := by
    unfold slot
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  have hF : openFrame = 18056 := rfl
  rw [BitVec.toNat_and, h4, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {f f' : Nat} {k : Nat} {A : Cut2} {s0 st st' : MachineState}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {s : Sponge} {ws ws' : List (Nat × Nat)} {L : List (Nat × Nat)} {l : Label} {vs : List (BitVec 64)} {rs : List (BitVec 64 × Nat)} {N : Nat}

local notation "G" => ghosts m0 openFrame (gotAddr l :: vs)

/-- **The stack arguments too**, where a walk did not see them: they are off the stack. -/
theorem frSame_args {N : Nat} (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 16) (hS : openFrame + 8 ≤ S)
    {d d' : DataMem} (h : FrSame m0 openFrame (openFrame + 8 + N) L d d') (hq : ∀ q, ¬ scratchRet m0 S q → d'.get? q = d.get? q) : FrSame m0 openFrame (openFrame + 8 + 16) L d d' := fun i hi hr ↦ by
  by_cases h0 : i < openFrame + 8 + N
  · exact h i h0 hr
  · refine hq _ fun hx ↦ ?_
    have h1 := H.slot_nat (F := openFrame) hAr.wrap (by omega) hi
    have h2 := H.stkR.mp hx
    have h3 := H.rsp
    omega

/-- What the template `A` of a walk asks besides the state: its regions are the frame with `N` bytes of stack arguments, the GOT slot of `l` and `rs`. -/
structure GotTmpl (N S : Nat) (m0 : MachineData) (A : Cut2) (l : Label) (vs : List (BitVec 64)) (rs : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  sym : l ∈ runtimeSyms
  regions : A.regions (ghosts m0 openFrame (gotAddr l :: vs)) = frameReg m0 openFrame N :: (gotAddr l, 8) :: rs
  seen : ∀ r ∈ rs, Seen S m0 N d r
  apart : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  got : ∀ r ∈ rs, Apart (gotAddr l) 8 r.1 r.2

variable (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 N)
  (hg : ∀ i < N, GotApart (off (off (rspOf m0) 8) i) 1) (hS : openFrame + 8 ≤ S)
include H hAr hg hS

theorem GotTmpl.all (hT : GotTmpl N S m0 A l vs rs st.data.dmem) (h : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' sc.lines own st.data) :
    (∀ r ∈ (gotAddr l, 8) :: rs, Seen S m0 N st.data.dmem r) ∧ ((gotAddr l, 8) :: rs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
  ⟨fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ e ▸ got_seen H hg h hT.sym) (hT.seen r), List.pairwise_cons.mpr ⟨hT.got, hT.apart⟩⟩

theorem GotTmpl.places (hT : GotTmpl N S m0 A l vs rs st.data.dmem) (h : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' sc.lines own st.data) : Places st.data.dmem (A.regions G) := by
  obtain ⟨h1, h2⟩ := hT.all H hAr hg hS h
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [hT.regions] at hr
    exact (List.mem_cons.mp hr).elim (fun e ↦ e ▸ ⟨frameReg_map H hAr h hS, frameReg_wrap H hAr hS⟩) fun hr ↦ ⟨(h1 r hr).map, (h1 r hr).noWrap⟩
  · rw [hT.regions]
    exact List.pairwise_cons.mpr ⟨fun r hr ↦ frameReg_apart H hAr hS (h1 r hr), h2⟩

/-- **A walk from a template with a GOT slot.** RSP and the slot need no proof. -/
theorem got_walk (hT : GotTmpl N S m0 A l vs rs st.data.dmem) (h : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' sc.lines own st.data) {code : List Directive}
    (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hpc : st.pc = Host.addrOf (k + A.i)) {regs : List (Reg64 × Sym)} {words : List Write}
    (hAr' : A.regs = (.rsp, .ptr 0 8) :: regs) (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval (A.envAt k G st.data)) (hAw : A.words = ⟨1, 0, 8, .label l⟩ :: words)
    (hwords : ∀ w ∈ words, w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k G st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k G st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k G st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) (hal : A.aliases = [])
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k G st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k G st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k G st.data) k) lv) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k G st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hP := hT.places H hAr hg hS h
  have b0 : (A.envAt k G st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (openFrame + 8) := by
    show (((A.regions G)[0]?).map (·.1)).getD 0 = _
    rw [hT.regions]; rfl
  have b1 : (A.envAt k G st.data).base 1 = gotAddr l := by
    show (((A.regions G)[1]?).map (·.1)).getD 0 = _
    rw [hT.regions]; rfl
  refine any_walk hp hw hP hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) hlab (fun p hp' ↦ by rw [hal] at hp'; cases hp') hv hb hret hs cont
  · rw [hAr'] at hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · show rspOf st.data = (A.envAt k G st.data).base 0 + BitVec.ofInt 64 8
      rw [b0, h.rsp, body_rsp]; rfl
    · exact hregs p hp'
  · rw [hAw] at hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    · refine ⟨rfl, ?_⟩
      show WordAt _ ((A.envAt k G st.data).base 1 + BitVec.ofNat 64 0) 8 (Kraken.label! l).toBitVec.toNat
      rw [b1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact ((got_at h).1 l hT.sym).1
    · exact hwords w hw'

/-- **A leaf that writes only the frame.** -/
theorem frame_leaf' (hT : GotTmpl N S m0 A l vs rs st.data.dmem) (h : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' sc.lines own st.data) {lf : Leaf}
    (hl : lf.Holds (A.envAt k G st.data) k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = openFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : frameLim openFrame lim = true) :
    CallKept rt S σ T pool wp tb cell sc f' (a.owned ++ a.psBufs.blocks) a.ps m0 σ' sc.lines own st'.data ∧ FrSame m0 openFrame (openFrame + 8 + N) (frOf lim) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨h1, h2⟩ := hT.all H hAr hg hS h
  have hl' := List.all_eq_true.mp hlim
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hl'
  obtain ⟨h3, h4, h5⟩ := tmpl_leaf H hAr h (by decide) hS hT.regions h1 h2 hl hsp ho hw fun p hp' ↦ .inl (hl' p hp')
  exact ⟨h3, h4, fun q hq ↦ h5 q hq fun p hp' h0 ↦ absurd (hl' p hp').1 h0⟩

/-- **`Hold` at such a leaf.** -/
theorem Hold.leaf (hAr' : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 16) (hT : GotTmpl N S m0 A l vs rs st.data.dmem) (h : Hold rt S σ T pool wp tb cell sc a m0 openFrame σ' own s ws st.data) {lf : Leaf}
    (hl : lf.Holds (A.envAt k G st.data) k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = openFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : frameLim openFrame lim = true) (hs : ∀ w ∈ ws', w ∈ ws) (hc : clearAll (frOf lim) ws' = true) :
    Hold rt S σ T pool wp tb cell sc a m0 f' σ' own s ws' st'.data ∧ FrSame m0 openFrame (openFrame + 8 + 16) (frOf lim) st.data.dmem st'.data.dmem ∧ OwnSame own st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2', h3⟩ := frame_leaf' H hAr hg hS hT h.kept hl hsp ho hw hlim
  have h2 := frSame_args H hAr' hS h2' h3
  have hos : OwnSame own st.data.dmem st'.data.dmem := fun b hb q hq ↦ h3 q (h.kept.own_stk H hb hq)
  exact ⟨h.step h1 h.taken h2 (fun b hb ↦ hos b (h.taken b hb)) (fun q hq ↦ h3 q fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩) hs hc, h2, hos⟩

omit H hAr hg hS in
/-- A word of the frame at a leaf, with its value. -/
theorem leaf_ofr (hT : GotTmpl N S m0 A l vs rs st.data.dmem) {lf : Leaf} (hl : lf.Holds (A.envAt k G st.data) k st') (o : Nat) (v : Sym) {x : BitVec 64} {n : Nat}
    (h : hasWord A lf.S 0 (o + 8) v = true) (hx : v.eval (A.envAt k G st.data) = x) (hn : x.toNat = n) : OfrWord m0 o n st'.data := by
  have := tmpl_word (st := st) hT.regions hl h
  rw [hx, hn] at this
  exact this

end

end

end ProverAsm.Whir.Open.Target
