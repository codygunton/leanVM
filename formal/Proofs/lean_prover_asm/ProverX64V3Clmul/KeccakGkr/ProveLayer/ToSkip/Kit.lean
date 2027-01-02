module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.At
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Kit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Keep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Cuts
import ProverAsm.Heavy

/-!
# Steps between the places of a stretch of `prove_layer` (x86-64)

- `ConstAt`, `LRun.const`: a constant of the linked file along the run: its bytes, and that nothing of the run is there;
- `LRun.wrote`: the run across a callee that writes only its stack and a range of the frame;
- `Pl`: a place, with the bytes of the frame's ranges `R` and of the blocks `L` as at the stretch's start; `Pl.step`: the next one;
- `frame_match`, `AtL.walk`: a walk from a place whose leaves are all at one `To`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll table_fixed)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt add_add_ofNat not_unm_of_isSome)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (bdOk bdOk_spec)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **The constant `bs` at `a`** in the state `d` of the run: its bytes, none of them the stack's, the runtime's, the transcript's or the run's own. -/
structure ConstAt [Kraken.Labels] (c : LCall) (bl : List Region) (pv : VecHdr) (σc : RtState) (d : MachineData) (a : BitVec 64) (bs : List UInt8) : Prop where
  bytes : BytesAt d.dmem a bs
  noWrap : NoWrap a bs.length
  off : ∀ q, InRange a bs.length q → ¬scratchRet c.m0 c.N q ∧ ¬Born σc d.dmem q ∧ ¬PsB c pv q ∧ ¬Ours c bl q

/-- The ranges `dr`, in the kit's offsets, leave the ranges `R`, in the code's offsets, alone. -/
def offR (R dr : List (Nat × Nat)) : Bool := R.all fun ab ↦ decide (ab.2 + 16 ≤ 74480) && dr.all fun cd ↦ decide (ab.2 + 16 ≤ cd.1) || decide (cd.2 ≤ ab.1 + 16)

/-- **A place of a stretch**: the run at directive `i`, the frame's ranges `R` and the blocks `L` with the bytes of `ms`. -/
structure Pl [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (i : Nat) (R : List (Nat × Nat)) (L : List Region)
    (ms : DataMem) (st : MachineState) : Prop extends AtL k c lines bl sp' pf' pv σc i st where
  fr : Same (FrB c.m0 R) ms st.data.dmem
  hp : Same (BlB L) ms st.data.dmem

/-- **The entry of `l`** in a stretch, called before directive `i`. -/
structure PlCall [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (l : Label) (i : Nat) (R : List (Nat × Nat))
    (L : List Region) (ms : DataMem) (st : MachineState) : Prop extends AtCall k c lines bl sp' pf' pv σc l i st where
  fr : Same (FrB c.m0 R) ms st.data.dmem
  hp : Same (BlB L) ms st.data.dmem

/-- The state of a walk: the frame, the regions of the sizes `ss`, all read-only. -/
def fS (ss : List Nat) (known : List (Reg64 × Sym)) (bd : List (Sym × Nat)) (lb : List (Label × Nat)) (al : List (Sym × Nat × Int)) : SState :=
  initRo ((List.range ss.length).map (· + 1)) (74480 :: ss) ((.rsp, .ptr 0 16) :: known) lb bd al

/-- The offsets `os` of the code are multiples of `16`. -/
def al16 (os : List Nat) : List (Sym × Nat) := os.map fun o ↦ alignFactAt 0 (o + 16) 16

end

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ2 : RtState} {d d' : MachineData}

/-- **A table of the linked file along the run.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.const (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) :
    ConstAt c bl pv σc d (Kraken.label! t.1).toBitVec t.2 := by
  have hf := table_fixed (I := proveImageAll) ht
  have hoff := fun q (hq : InRange (Kraken.label! t.1).toBitVec t.2.length q) ↦ he.image.2 q ⟨_, hf, hq⟩
  have hnw : NoWrap (Kraken.label! t.1).toBitVec t.2.length := he.link.noWrap _ (List.mem_append_left _ hf)
  have hpr : ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → ¬Prov c q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hoff q hq
    rintro (h | h | h | h)
    · exact h2 h
    · exact not_unm_of_isSome h1 h
    · exact h7 (.inr (.inr h))
    · exact h6 (block_blocks h)
  refine ⟨fun i hi ↦ ?_, hnw, fun q hq ↦ ?_⟩
  · have hq : InRange (Kraken.label! t.1).toBitVec t.2.length ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hoff _ hq
    have hp := hpr _ hq
    refine (h.frame.get_eq h2 ?_ (fun hg ↦ hp (.inr (.inr hg))) h1).trans ((he.image.1.table t ht).1 i hi)
    rintro (h' | h' | h' | h' | h')
    · exact h3 (scratch_ret h')
    · exact h4 (out_rs (.inl h'))
    · exact h4 (out_rs (.inr h'))
    · exact h5 h'
    · exact h7 h'
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hoff q hq
    have hp := hpr q hq
    refine ⟨h3, fun hb ↦ hp (h.born hb), fun hb ↦ ?_, fun ho ↦ ho.elim (fun ho ↦ h4 (out_rs ho)) fun ⟨b, hb, ho⟩ ↦ hp ((h.blocks b hb).2.2 q ho)⟩
    rcases hb with hb | ⟨b, hb, hin⟩
    · exact h5 hb
    · exact (hT_blocks hb).elim (fun hb ↦ hp (h.pvFrom q ⟨b, hb, hin⟩)) fun hb ↦ h6 ⟨b, hb.1, hin⟩

/-- A constant is a region of a walk. -/
theorem ConstAt.reg (he : LEntry c) {a : BitVec 64} {bs : List UInt8} (h : ConstAt c bl pv σc d a bs) (h0 : 0 < bs.length) : Reg1 c.dc d (a, bs.length) :=
  ⟨h0, fun i hi ↦ by rw [h.bytes i hi]; rfl, h.noWrap, fun q hq hin ↦ (h.off q hq).1 (he.stk_ret (he.frameOk.1.frame_stk hin))⟩

/-- A byte of a block that the run holds is kept by what does not take or write it. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.blockKeep (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {b : Region} (hb : b ∈ bl) {q : BitVec 64} (hq : InRange b.1 b.2 q) : Keep c σc d.dmem q := by
  have hn := h.live_off (h.blocks b hb).1 hq
  exact ⟨by cases hg : d.dmem.get? q with
    | none => exact absurd (.inr (by rw [hg]; rfl)) hn
    | some _ => rfl, fun ho ↦ hn (.inl ho), fun hs ↦ (h.block_off he hb hq).1 (he.stk_ret hs)⟩

/-- A block that the run holds is a region of a walk. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.blockReg (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {b : Region} (hb : b ∈ bl) : Reg1 c.dc d b :=
  ⟨(h.blocks b hb).2.1, fun _ hi ↦ (h.blockKeep he hb (inRange_of_lt _ hi)).1, (h.frame.2.2.1.2.2 b (h.blocks b hb).1).2.1,
    fun _ hq hin ↦ (h.blockKeep he hb hq).2.2 (he.frameOk.1.frame_stk hin)⟩

/-- **After a callee that writes only its stack and the frame's `n` bytes from `o`.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.wrote (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si) {o n : Nat} (ho : o + n ≤ 74480)
    (hk : Kept d.dmem d'.dmem) (hs : SameOutside d.dmem d'.dmem fun q ↦ InRange (c.l + BitVec.ofNat 64 o) n q ∨ scratch d Si q) (hr' : rspOf d' = rspOf d + 8#64) (hdf' : d'.df = false) (hbp' : reg d' .rbp = reg d .rbp) :
    LRun c lines bl sp' pf' pv σc d' ∧ LSt c.dc 16 (KeepBut c σc d.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16), (o, o + n)] d σc d' := by
  have hst : ∀ q, (scratch d Si q ∨ InRange (c.l + BitVec.ofNat 64 o) n q) → scratchRet c.m0 c.N q := fun q hq ↦ he.stk_ret <| by
    rcases hq with hq | hq
    · exact scratchRet_stk he.frameOk.1 hr (he.fits hSi) (scratch_ret hq)
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      rw [add_add_ofNat]
      exact he.frameOk.1.frame_stack (o := o + i) (show o + i < 74480 by omega)
  have hF : Skip.Frame c.rt σc σc (fun q ↦ scratch d Si q ∨ InRange (c.l + BitVec.ofNat 64 o) n q) (fun _ ↦ False) d d' :=
    Skip.Frame.of_heap_writes h.frame.2.1 h.frame.2.2.1 h.frame.2.2.2.2.2.1 hk (fun q hq ↦ hs q fun h' ↦ hq h'.symm) (fun q hq ho ↦ h.fix_off he (.inl (hst q hq)) (.inl ho))
      (fun q hq ↦ h.stackMapped he (hst q hq)) fun l hl i hi hq ↦ (h.got_off he hl hi).1 (hst _ hq)
  exact h.after (bl' := bl) (D := fun _ ↦ False) he hr hdf hSi hF hr' hdf' hbp' (List.mem_cons_self ..) (fun q hq ↦ hq.imp_right fun hq ↦ .inl <| by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + i, by omega, by simp, by simp only; omega, add_add_ofNat _ _ _⟩) (fun _ hq ↦ hq.elim)
    (fun _ hq ↦ hq.elim) (fun _ hb ↦ .inl hb) (fun _ hb ↦ .inl hb) (fun b hb ↦ ⟨(h.blocks b hb).1, .inl hb⟩) h.blApart

omit [Kraken.Labels] in
theorem allOf_of {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | x :: _, h => ⟨h x List.mem_cons_self, allOf_of fun y hy ↦ h y (List.mem_cons_of_mem _ hy)⟩

/-- **The machine at a place is as a walk starts**, from its registers, its labels, its aliases. -/
theorem frame_match (he : LEntry c) (hr : rspOf d = c.l + 16#64) {rs : List (BitVec 64 × Nat)} {known : List (Reg64 × Sym)} {bd : List (Sym × Nat)} {lb : List (Label × Nat)} {al : List (Sym × Nat × Int)} {ret : BitVec 64}
    (hb : bd.all bdOk = true) (hk : ∀ p ∈ known, d.regs.get64 p.1 = p.2.eval (LEnv d c.dc rs ((List.range rs.length).map (· + 1)) ret))
    (hl : ∀ p ∈ lb, (LEnv d c.dc rs ((List.range rs.length).map (· + 1)) ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ al, p.1.eval (LEnv d c.dc rs ((List.range rs.length).map (· + 1)) ret) = (LEnv d c.dc rs ((List.range rs.length).map (· + 1)) ret).base p.2.1 + BitVec.ofInt 64 p.2.2) :
    Match (LEnv d c.dc rs ((List.range rs.length).map (· + 1)) ret) (fS (rs.map (·.2)) known bd lb al) d := by
  have hlen : (rs.map (·.2)).length = rs.length := List.length_map _
  unfold fS
  rw [hlen]
  refine match_ofMachine_ro ⟨rfl, ?_⟩ ⟨hr, allOf_of hk⟩ (allOf_of hl) (allOf_of fun q hq ↦ bdOk_spec he (List.all_eq_true.mp hb q hq) rfl) (allOf_of ha)
  clear * -
  induction rs with
  | nil => trivial
  | cons r rs ih => exact ⟨rfl, ih⟩

end

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp' sp2 : Sponge} {pf' pf2 : List UInt8} {pv pv2 : VecHdr} {σc σ2 : RtState} {i j : Nat} {st st' : MachineState}
  {R : List (Nat × Nat)} {L : List Region} {ms : DataMem} {l : Label} {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)} {r : Nat}

/-- What a step keeps of the frame's ranges and of the blocks. -/
theorem same_step (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hf : Same (FrB c.m0 R) ms st.data.dmem) (hh : Same (BlB L) ms st.data.dmem)
    (S : LSt c.dc r (KeepBut c σc st.data.dmem G D) dr st.data σ2 st'.data) (hR : offR R dr = true) (hL : L ⊆ bl) (hG : ∀ q, BlB L q → ¬G q ∧ ¬D q) :
    Same (FrB c.m0 R) ms st'.data.dmem ∧ Same (BlB L) ms st'.data.dmem :=
  ⟨fun q hq ↦ (LSt.sameFr rfl S hR q hq).trans (hf q hq), fun q hq ↦ by
    obtain ⟨b, hb, hin⟩ := hq
    exact (S.keep q ⟨h.blockKeep he (hL hb) hin, hG q ⟨b, hb, hin⟩⟩).1.trans (hh q ⟨b, hb, hin⟩)⟩

/-- **The next place.** -/
theorem Pl.step (he : LEntry c) (h : Pl k c lines bl sp' pf' pv σc i R L ms st) {lines' : Nat → BitVec 64 × Nat} (h' : AtL k c lines' bl' sp2 pf2 pv2 σ2 j st')
    (S : LSt c.dc r (KeepBut c σc st.data.dmem G D) dr st.data σ2 st'.data) (hR : offR R dr = true) (hL : L ⊆ bl) (hG : ∀ q, BlB L q → ¬G q ∧ ¬D q) :
    Pl k c lines' bl' sp2 pf2 pv2 σ2 j R L ms st' :=
  have := same_step he h.run h.fr h.hp S hR hL hG
  ⟨h', this.1, this.2⟩

/-- **A callee's entry after a place.** -/
theorem Pl.toCall (he : LEntry c) (h : Pl k c lines bl sp' pf' pv σc i R L ms st) (h' : AtCall k c lines bl sp' pf' pv σc l j st')
    (S : LSt c.dc r (KeepBut c σc st.data.dmem G D) dr st.data σc st'.data) (hR : offR R dr = true) (hL : L ⊆ bl) (hG : ∀ q, BlB L q → ¬G q ∧ ¬D q) :
    PlCall k c lines bl sp' pf' pv σc l j R L ms st' :=
  have := same_step he h.run h.fr h.hp S hR hL hG
  ⟨h', this.1, this.2⟩

/-- **The place after a callee.** -/
theorem PlCall.step (he : LEntry c) (h : PlCall k c lines bl sp' pf' pv σc l i R L ms st) {lines' : Nat → BitVec 64 × Nat} (h' : AtL k c lines' bl' sp2 pf2 pv2 σ2 j st')
    (S : LSt c.dc r (KeepBut c σc st.data.dmem G D) dr st.data σ2 st'.data) (hR : offR R dr = true) (hL : L ⊆ bl) (hG : ∀ q, BlB L q → ¬G q ∧ ¬D q) :
    Pl k c lines' bl' sp2 pf2 pv2 σ2 j R L ms st' :=
  have := same_step he h.run h.fr h.hp S hR hL hG
  ⟨h', this.1, this.2⟩

/-- Fewer ranges and blocks. -/
theorem Pl.sub (h : Pl k c lines bl sp' pf' pv σc i R L ms st) {R' : List (Nat × Nat)} {L' : List Region} (hR : subR R' R = true) (hL : L' ⊆ L) : Pl k c lines bl sp' pf' pv σc i R' L' ms st :=
  ⟨h.toAtL, h.fr.mono fun _ hq ↦ hq.sub hR, h.hp.mono fun _ ⟨b, hb, hq⟩ ↦ ⟨b, hL hb, hq⟩⟩

/-- **A walk from a place that writes only the frame**, all of whose leaves are at `T`. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.walk (hp : Placed Rows.layerCode k) (he : LEntry c) (h : AtL k c lines bl sp' pf' pv σc i st) {rs : List (BitVec 64 × Nat)} (hrs : ∀ e ∈ rs, Reg1 c.dc st.data e) {ret : BitVec 64}
    {jt : List (Nat × Nat)} {cuts : List Nat} {S0 : SState} (hm : Match (LEnv st.data c.dc rs ((List.range rs.length).map (· + 1)) ret) S0 st.data) {T : To} (hT : T.hp = [])
    (hw : ∃ lv, run Rows.layerCode jt cuts i S0 = some lv ∧ lv.all (fun lf ↦ [T].any (·.ok lf)) = true) (hret : T.stop.RetOk (LEnv st.data c.dc rs ((List.range rs.length).map (· + 1)) ret) k)
    {Q : MachineState → Prop} (cont : ∀ st', Went k c lines bl sp' pf' pv σc (LEnv st.data c.dc rs ((List.range rs.length).map (· + 1)) ret) T st st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have L0 := h.run.lst he h.rsp h.df
  refine h.run.go hp he h.rsp h.df h.pc (L0.wf hrs fun j hj ↦ List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) hm hw (fun T' hT' ↦ by rw [List.mem_singleton.mp hT']; exact hret)
    (fun T' hT' q ⟨x, hx, _⟩ ↦ by rw [List.mem_singleton.mp hT', hT] at hx; cases hx) fun T' hT' st' W ↦ cont st' (by rw [← List.mem_singleton.mp hT']; exact W)

omit [Host] in
theorem noHeap [Kraken.Labels] {T : To} (hT : T.hp = []) {env : Env} {q : BitVec 64} (h : T.Heap env q) : False := by
  obtain ⟨x, hx, -⟩ := h
  rw [hT] at hx
  cases hx

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.const
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.wrote
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.walk
