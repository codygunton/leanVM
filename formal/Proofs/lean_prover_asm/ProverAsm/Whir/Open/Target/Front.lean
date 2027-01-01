module

public import ProverAsm.Whir.Open.Target.Bag
public import ProverAsm.Whir.Open.Target.More
public import ProverAsm.Whir.Open.Target.Walks
import all ProverAsm.Whir.Open.Target.Walks
import ProverAsm.Whir.X64.FoldRows.Body
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The batching challenge and its powers (x86-64)

From directive 1627 to 1650: the coordinate weights are copied, the sponge gives the batching challenge, and `powers` makes its powers. No ground challenge waits here: the ring switch has just drawn.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The words of the call's arguments that the stretch keeps. -/
def baseW (a : OpenArgs) : List (Nat × Nat) :=
  [(16, a.stackVec.toNat), (72, a.μ), (216, 1), (256, a.data.toNat), (280, a.ps.toNat), (336, a.config.toNat), (18064, a.rest.length), (128, a.claims.toNat), (272, ringBlock a.μ a.layout)]

/-- The words at 1627: the `Vec` of the one state, the number of all claims, the span. -/
def startW (a : OpenArgs) (sb : BitVec 64 × Nat) (cb : Nat) : List (Nat × Nat) := (232, cb) :: (240, sb.1.toNat) :: (248, 1) :: (88, a.rest.length + 1) :: (440, 2) :: baseW a

/-- The blocks that stay up to the end of the stretch: those that the call took, the point's, the powers'. -/
def kbOf (a : OpenArgs) (pt : BitVec 64 × Nat) (ct : Nat) (pw : BitVec 64) : List (BitVec 64 × Nat) :=
  a.owned ++ a.psBufs.blocks ++ ((if ct = 0 then [] else [pt]) ++ [(pw, 24 * (a.rest.length + 1))])

/-- **What the memory `d1` at 1650 has**, in these blocks and in the frame. -/
structure Base (a : OpenArgs) (m0 : MachineData) (pt : BitVec 64 × Nat) (ct : Nat) (pw : BitVec 64) (d1 : DataMem) : Prop where
  nodup : (kbOf a pt ct pw).Nodup
  point : EsAt d1 pt.1 a.point
  cap : a.point.length ≤ ct ∧ (ct ≠ 0 → pt.2 = 24 * ct)
  buf : ct < 2 ^ 63 ∧ pt.1 ≠ 0 ∧ pt.1.toNat % 8 = 0
  powers : EsAt d1 pw (openPowers a)
  weights : EsAt d1 (slot m0 openFrame 13400) (coordinateWeights (ringDraw a).1)

/-- **The one state of the ring switch**, in the block `sb`: the `Vec` of the claim's point. -/
structure OneState (a : OpenArgs) (pt : BitVec 64 × Nat) (ct cb : Nat) (pw : BitVec 64) (sb : BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  held : sb ∈ own
  out : sb ∉ kbOf a pt ct pw
  size : sb.2 = proveStateBytes * cb ∧ cb ≠ 0
  words : WordAt d sb.1 8 ct ∧ WordAt d (off sb.1 8) 8 pt.1.toNat ∧ WordAt d (off sb.1 16) 8 a.point.length

end

public section

/-! ## Values -/

theorem ofNat_nat {v : Nat} (h : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem word_lt {d : DataMem} {p : BitVec 64} {v : Nat} (h : WordAt d p 8 v) : v < 2 ^ 64 := h.2 ▸ wordOf_lt_pow _ _ 8

theorem ofNat_wd {d : DataMem} {p : BitVec 64} {v : Nat} (h : WordAt d p 8 v) : (BitVec.ofNat 64 v).toNat = v := ofNat_nat (word_lt h)

/-- A mapped word has a value. -/
theorem some_word {d : DataMem} {p : BitVec 64} (h : Mapped d p 8) : ∃ v : BitVec 64, WordAt d p 8 v.toNat :=
  ⟨BitVec.ofNat 64 (wordOf d p 8), h, (ofNat_nat (wordOf_lt_pow _ _ 8)).symm⟩

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply, ext, low]

/-- Whether a word is `0`. -/
theorem test_zero (x : BitVec 64) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x = 0) := by
  show (BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth 64 x &&& BitVec.setWidth 64 x)) == BitVec.setWidth 64 (BitVec.ofNat 64 0)) = _
  simp only [BitVec.setWidth_eq, BitVec.and_self]
  rfl

/-- Scalars that were copied. -/
theorem es_copied {d d' : DataMem} {p q : BitVec 64} {xs : List E} {n : Nat} (h : EsAt d p xs) (hl : 24 * xs.length = n) (hw : NoWrap q n)
    (hc : ∀ i < n, d'.get? (q + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : EsAt d' q xs := by
  subst hl
  exact ⟨hw, fun i hi ↦ (hc i (by rwa [length_flatMap NativeProver.Transcript.length_toBytes xs] at hi)).trans (h.2 i hi)⟩

/-- Scalars of the frame that a step leaves. -/
theorem es_frame {m0 : MachineData} {L : List (Nat × Nat)} {d d' : DataMem} {xs : List E} {o n : Nat} (hf : FrSame m0 openFrame (openFrame + 8 + 16) L d d') (h : EsAt d (slot m0 openFrame o) xs)
    (hl : 24 * xs.length = n) (hc : (clear L o n && Nat.ble (o + n) (openFrame + 24)) = true) : EsAt d' (slot m0 openFrame o) xs := by
  subst hl
  rw [Bool.and_eq_true, Nat.ble_eq] at hc
  exact (Eqs.ofFrame hf hc.1 hc.2).es h

/-- A word of copied bytes. -/
theorem word_copied {d d' : DataMem} {p q : BitVec 64} {n o v : Nat} (h : WordAt d (p + BitVec.ofNat 64 o) 8 v) (ho : o + 8 ≤ n)
    (hc : ∀ i < n, d'.get? (q + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : WordAt d' (q + BitVec.ofNat 64 o) 8 v := by
  exact ProverAsm.Runtime.wordAt_of_digits (Nat.lt_of_lt_of_eq (word_lt h) (by decide)) fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hc _ (by omega), BitVec.ofNat_add, ← BitVec.add_assoc, h.byte hi]

theorem weights_len (cs : List E) : (coordinateWeights cs).length = 192 := by simp [coordinateWeights]

theorem powers_len (a : OpenArgs) : (openPowers a).length = a.rest.length + 1 := by
  have h : ∀ (r : E) (n : Nat), (powers r n).length = n := fun r n ↦ ProverAsm.Model.Whir.StackOpen.length_powersFrom 1 r n
  exact h _ _

theorem slot_off (m0 : MachineData) (o x : Nat) : slot m0 openFrame o + BitVec.ofNat 64 x = slot m0 openFrame (o + x) := by
  unfold slot
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The tag of a sponge where no ground challenge waits. -/
theorem tag_word {d : DataMem} {p : BitVec 64} {s : Sponge} (h : Statement.Transcript.X64.StateAt d p s) (hg : s.ground = none) : WordAt d p 8 0 := by
  have h0 := ProverAsm.Transcript.X64Tier.FsAt.tag_zero h hg
  exact ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi ↦ by rw [h0 i hi]; simp

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {kb own : List (BitVec 64 × Nat)} {fs : List (Nat × Nat)} {f : Nat} {s : Sponge} {ws : List (Nat × Nat)} {s0 st st' : MachineState} {A : Cut2} {l : Label} {vs : List (BitVec 64)}
  {rs : List (BitVec 64 × Nat)} {R : MachineState → Prop} {sb pt : BitVec 64 × Nat} {cb ct N : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Bag'" => Bag rt S σ T pool wp tb cell sc a m0
local notation "G" => ghosts m0 openFrame (gotAddr l :: vs)
local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k

/-- A pointer into the frame. -/
theorem slot_eval (hT : GotTmpl N S m0 A l vs rs st.data.dmem) (o : Nat) : (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k G st.data) = slot m0 openFrame o := by
  have h0 : (A.envAt k G st.data).base 0 = fb m0 := by
    show (((A.regions G)[0]?).map (·.1)).getD 0 = _
    rw [hT.regions]; rfl
  show (A.envAt k G st.data).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [h0, BitVec.ofInt_natCast]
  exact fb_slot m0 o

/-- A register with such a pointer. -/
theorem leaf_slot (hT : GotTmpl N S m0 A l vs rs st.data.dmem) {lf : Leaf} (hl : lf.Holds (A.envAt k G st.data) k st') {r : Reg64} (o : Nat) (h : lf.S.reg r = some (.ptr 0 ((o + 8 : Nat) : Int))) :
    reg st'.data r = slot m0 openFrame o := (tmpl_reg hl h).trans (slot_eval hT o)

/-- The label of the GOT slot. -/
theorem got_base (hT : GotTmpl N S m0 A l vs rs st.data.dmem) : (A.envAt k G st.data).base 1 = (Kraken.Labels.label! (gotLabel l)).toBitVec := by
  show (((A.regions G)[1]?).map (·.1)).getD 0 = _
  rw [hT.regions]; rfl

/-- The frame is off the bytes of a held block, and its places are mapped. -/
theorem slot_map (E : Env') (h : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' sc.lines own st.data) {o n : Nat} (ho : o + n ≤ openFrame + 8) :
    Mapped st.data.dmem (slot m0 openFrame o) n ∧ NoWrap (slot m0 openFrame o) n := by
  rw [← fb_slot]
  exact fr_region E h (by omega)

theorem slot_apart (E : Env') {o n o' n' : Nat} (ho : o + n ≤ openFrame + 8) (ho' : o' + n' ≤ openFrame + 8) (h : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (slot m0 openFrame o) n (slot m0 openFrame o') n' := by
  rw [← fb_slot, ← fb_slot]
  exact fr_apart E (by omega) (by omega) (by omega)

/-- **The cut at 1627 as a bag** on its own memory. -/
theorem batch_bag (E : Env') (h : AtBatch rt S σ T pool wp tb cell sc a m0 σ' st.data sb pt cb ct) :
    Bag' st.data.dmem (batchOwn a sb pt ct) [] openFrame σ' (batchOwn a sb pt ct) (ringDraw a).2 (startW a sb cb) st.data := by
  have H := E.home
  have hk := h.base.kept
  have hin : ∀ b ∈ taken, b ∈ batchOwn a sb pt ct := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)
  obtain ⟨⟨c, v0, v8, v16, -⟩, hcb, -⟩ := h.states
  refine ⟨⟨hk, h.state, hin, fun b hb q hq ↦ h.base.quiet q fun hx ↦ ?_, fun w hw ↦ ?_⟩, fun _ h ↦ h, fun _ _ _ _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  · have hb' : b ∈ taken := List.mem_append_left _ hb
    obtain ⟨h1, h2⟩ := live_byte H.rt.2.2.1 (H.live b hb') hq
    rcases hx with hx | hx | hx | hx
    · exact h2 hx
    · exact H.stk_blocks (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)) ⟨b, List.mem_cons_of_mem _ hb', hq⟩
    · rw [Option.isNone_iff_eq_none.mp hx] at h1
      cases h1
    · exact H.ps_blocks (Nat.lt_of_lt_of_le hx (by decide)) ⟨b, hb', hq⟩
  · have w := h.base.words
    simp only [startW, baseW, List.mem_cons, List.not_mem_nil, or_false] at hw
    have e8 : off (ofr m0 232) 8 = ofr m0 240 := slot_off m0 232 8
    have e16 : off (ofr m0 232) 16 = ofr m0 248 := slot_off m0 232 16
    rw [e8] at v8
    rw [e16] at v16
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt hcb
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt v8
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt v16
    all_goals exact w _ (by simp [openKept])

/-- **From 1627 to 1644**: the batching challenge. -/
theorem to_draw (E : Env') (h : AtBatch rt S σ T pool wp tb cell sc a m0 σ' st.data sb pt cb ct) (hpc : st.pc = Host.addrOf (k + 1627)) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 1644) → Bag' st.data.dmem (batchOwn a sb pt ct) [] openFrame σ' (batchOwn a sb pt ct) (batchDraw a).2 (startW a sb cb) st'.data →
      EsAt st'.data.dmem (slot m0 openFrame 5248) [(batchDraw a).1] → EsAt st'.data.dmem (slot m0 openFrame 13400) (coordinateWeights (ringDraw a).1) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := E.home
  have b0 := batch_bag E h
  have hwl := weights_len (ringDraw a).1
  have T1 : GotTmpl 16 S m0 t1 "memcpy" [] [] st.data.dmem := .nil (by decide) rfl
  refine b0.walk E (Nat.le_refl 16) T1 w1 hpc rfl rfl trivial trivial ⟨got_base T1, trivial⟩ rfl trivial trivial ⟨rfl, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, trivial⟩
  obtain ⟨b1, f1, -⟩ := b0.leaf (ws' := startW a sb cb) (fs' := []) (f' := openFrame + 8) E (Nat.le_refl 16) T1 hl1 [(0, 0, 8)] (o := 0) (wo := [232, 240, 248, 88, 440, 16, 72, 216, 256, 280, 336, 18064, 128, 272]) (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  have hw1 : EsAt s1.data.dmem (slot m0 openFrame 5248) (coordinateWeights (ringDraw a).1) := es_frame f1 h.weights (by rw [hwl]) (n := 4608) (by decide)
  refine b1.copy (ws' := startW a sb cb) (fs' := []) (n := 4608) E (o := 13400) (D := slot m0 openFrame 5248) (by decide) (by decide) hl1.2.2.1 (leaf_slot T1 hl1 13400 (by decide +kernel))
    (by rw [tmpl_reg hl1 (r := .rdx) (v := .lit 4608) (by decide +kernel)]; rfl) (leaf_slot T1 hl1 5248 (by decide +kernel)) (slot_map E b1.hold.kept (by decide)) (slot_apart E (by decide) (by decide) (by decide))
    (fun _ h ↦ h) (fun _ h ↦ h) (wo := [232, 240, 248, 88, 440, 16, 72, 216, 256, 280, 336, 18064, 128, 272]) rfl (by decide +kernel) hr1 fun s2 hpc2 b2 f2 _ _ hc2 hr2 ↦ ?_
  rw [hl1.2.2.2] at hpc2
  have hw2 : EsAt s2.data.dmem (slot m0 openFrame 13400) (coordinateWeights (ringDraw a).1) := es_copied hw1 (by rw [hwl]) (slot_map E b2.hold.kept (by decide)).2 hc2
  -- The sponge has no ground challenge.
  have hg : (ringDraw a).2.ground = none := ProverAsm.Transcript.X64Tier.sampledN_ground (.inr (by decide))
  have htag := tag_word b2.hold.state.1 hg
  have hpsw : a.ps.toNat + 288 ≤ 2 ^ 64 := (H.regs _ List.mem_cons_self).1.1
  have hsee := ps_seen H E.args b2.hold.kept (k := 32) (by decide) (by decide)
  have sm : ∀ o, o + 8 ≤ 32 → Mapped s2.data.dmem (a.ps + BitVec.ofNat 64 o) 8 := fun o ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsee.map _ (by show o + i < 32; omega)
  obtain ⟨x1, hx1⟩ := some_word (sm 8 (by decide))
  obtain ⟨x2, hx2⟩ := some_word (sm 16 (by decide))
  obtain ⟨x3, hx3⟩ := some_word (sm 24 (by decide))
  have T2 : GotTmpl 16 S m0 t2 "memcpy" [a.ps, 0, x1, x2, x3] [(a.ps, 32)] s2.data.dmem := .one (by decide) rfl hsee (got_ps_apart H b2.hold.kept (by decide) (show 32 ≤ 288 by decide) (show 0 < 32 by decide))
  have al2 : ((alignFactAt 0 5256 16).1.eval (t2.envAt k (ghosts m0 openFrame (gotAddr "memcpy" :: [a.ps, 0, x1, x2, x3])) s2.data)).toNat < (alignFactAt 0 5256 16).2 := by
    have h1 := al_ok H E.fits (o := 5248) (by decide) (by decide)
    show (BinOp.apply .and .W64 ((Sym.ptr 0 ((5248 + 8 : Nat) : Int)).eval _) (BitVec.ofNat 64 15)).toNat < 1
    rw [slot_eval T2 5248]
    simpa [BinOp.apply, ext, low] using h1
  refine b2.walk E (Nat.le_refl 16) T2 w2 hpc2 rfl rfl trivial ⟨fw_ok T2 b2 (v := a.ps.toNat) rfl (by show (a.ps + BitVec.ofInt 64 0).toNat = _; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]),
      ⟨rfl, by show WordAt _ (a.ps + BitVec.ofNat 64 0) 8 0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact htag⟩, ⟨rfl, hx1⟩, ⟨rfl, hx2⟩, ⟨rfl, hx3⟩, trivial⟩
    ⟨got_base T2, trivial⟩ rfl trivial ⟨al2, trivial⟩ ⟨rfl, trivial, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 _ ↦ ?_, trivial⟩
  swap
  · have hc : (!(low .W64 (0 : BitVec 64) == low .W64 1#64)) = false := hl3.2.1.1
    exact absurd hc (by decide)
  obtain ⟨g1, g2⟩ := T2.all H E.args E.got E.fits b2.hold.kept
  have hreg2 : (t2.regions (ghosts m0 openFrame (gotAddr "memcpy" :: [a.ps, 0, x1, x2, x3])))[2]? = some (a.ps, 32) := rfl
  obtain ⟨k3, f3, q3⟩ := tmpl_leaf (f' := openFrame + 8) (o := 0) H E.args b2.hold.kept (by decide) E.fits T2.regions g1 g2 hl3 (by decide +kernel) (by decide) (lim := [(0, 0, 8), (2, 0, 8)]) (by decide +kernel)
    fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · refine .inr ⟨by decide, fun c n hc ↦ ?_⟩
        rw [hreg2, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨by decide, fun q hq ↦ .inl (Nat.lt_of_lt_of_le hq (by decide))⟩
  have htag3 : WordAt s3.data.dmem a.ps 8 0 := by
    have := region_word (st := s2) hl3 (o' := 0) hreg2 (.lit 0) (by decide +kernel) rfl
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have same3 : ∀ q, ¬ scratchRet m0 S q → s3.data.dmem.get? q = s2.data.dmem.get? q := fun q hq ↦ by
    by_cases hb : InRange a.ps 8 q
    · have e : q = a.ps + BitVec.ofNat 64 (q - a.ps).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e, htag3.byte hb, htag.byte hb]
    · refine q3 q hq fun p hp h0 c n hc ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact absurd rfl h0
      · rw [hreg2, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact fun hx ↦ hb ((inRange_iff (show a.ps.toNat + 8 ≤ 2 ^ 64 by omega)).mpr (by simpa using hx))
  have o3 : OwnSame (batchOwn a sb pt ct) s2.data.dmem s3.data.dmem := fun b hb q hq ↦ same3 q (b2.hold.kept.own_stk H hb hq)
  have h3 := b2.hold.step (ws' := startW a sb cb) k3 b2.hold.taken f3 (fun b hb ↦ o3 b (b2.hold.taken b hb)) (fun q hq ↦ same3 q fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩) (fun _ h ↦ h) rfl
  have hw3 : EsAt s3.data.dmem (slot m0 openFrame 13400) (coordinateWeights (ringDraw a).1) := es_frame f3 hw2 (by rw [hwl]) (n := 4608) (by decide)
  refine h3.duplex (ws' := startW a sb cb) (o := 5248) E.pre E.img E.tbs E.dup E.dsize hg (by decide) hl3.2.2.1 (leaf_slot T2 hl3 5248 (by decide +kernel))
    ((tmpl_reg hl3 (r := .rsi) (v := .ptr 2 0) (by decide +kernel)).trans (BitVec.add_zero a.ps)) (fun _ h ↦ h) rfl hr3 fun s4 hpc4 h4 f4 o4 hch hr4 ↦ ?_
  rw [hl3.2.2.2] at hpc4
  exact cont s4 hpc4 ((b2.next (L := frOf [(0, 0, 8), (2, 0, 8)]) h3 b2.sub f3 o3 (fun _ h ↦ h) rfl).next h4 b2.sub f4 o4 (fun _ h ↦ h) rfl) hch (es_frame f4 hw3 (by rw [hwl]) (n := 4608) (by decide)) hr4

/-- **From 1644 to 1650**: the powers, and with them the blocks that stay. -/
theorem to_powers (E : Env') (h : AtBatch rt S σ T pool wp tb cell sc a m0 σ' st.data sb pt cb ct) (hpc : st.pc = Host.addrOf (k + 1627)) (hr : Reaches s0 st) {calls : List LibSite}
    (stop : ∀ st', StageStop (openStage k calls) s0 st' → R st')
    (cont : ∀ st' σ'' pw, st'.pc = Host.addrOf (k + 1650) → Base a m0 pt ct pw st'.data.dmem →
      Bag' st'.data.dmem (kbOf a pt ct pw) [(13400, 4608)] openFrame σ'' ((pw, 24 * (a.rest.length + 1)) :: batchOwn a sb pt ct) (batchDraw a).2 ((344, a.rest.length + 1) :: (352, pw.toNat) :: (360, a.rest.length + 1) :: startW a sb cb) st'.data →
      OneState a pt ct cb pw sb ((pw, 24 * (a.rest.length + 1)) :: batchOwn a sb pt ct) st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwl := weights_len (ringDraw a).1
  have hfew : a.rest.length + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt E.few (by decide)
  refine to_draw E h hpc hr fun s1 hpc1 b1 hch hw1 hr1 ↦ ?_
  have T3 : GotTmpl 16 S m0 t3 "memcpy" [a.stackVec, BitVec.ofNat 64 (a.rest.length + 1)] [] s1.data.dmem := .nil (by decide) rfl
  refine b1.walk E (Nat.le_refl 16) T3 w3 hpc1 rfl rfl trivial ⟨fw_ok T3 b1 (v := a.stackVec.toNat) rfl rfl, fw_ok T3 b1 (v := a.rest.length + 1) rfl (ofNat_nat (by omega)), trivial⟩
    ⟨got_base T3, trivial⟩ rfl trivial trivial ⟨rfl, trivial⟩ hr1 ⟨fun s2 hl2 hr2 ↦ ?_, trivial⟩
  obtain ⟨b2, f2, -⟩ := b1.leaf (ws' := startW a sb cb) (fs' := []) (f' := openFrame + 8) E (Nat.le_refl 16) T3 hl2 [(0, 0, 8)] (o := 0) (wo := [232, 240, 248, 88, 440, 16, 72, 216, 256, 280, 336, 18064, 128, 272]) (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  have hch2 := (Eqs.ofFrame f2 (o := 5248) (n := 24) (by decide) (by decide)).es hch
  have hw2 := es_frame f2 hw1 (by rw [hwl]) (n := 4608) (by decide)
  refine b2.hold.powers (ws' := startW a sb cb) (o := 344) (o' := 5248) E.pre E.img E.tbs E.pow E.size (by decide) (by decide) (by decide) (Nat.succ_pos _) (by omega) hl2.2.2.1 (leaf_slot T3 hl2 344 (by decide +kernel))
    (leaf_slot T3 hl2 5248 (by decide +kernel)) ((congrArg BitVec.toNat (tmpl_reg hl2 (r := .rdx) (v := .var 20) (by decide +kernel))).trans (ofNat_nat (by omega))) hch2 (fun _ h ↦ h) rfl hr2 stop
    fun s3 σ'' pw hpc3 hpn h3 f3 o3 hv hu hr3 ↦ ?_
  rw [hl2.2.2.2] at hpc3
  have hnd := own_nodup h.base.kept
  have hw3 := es_frame f3 hw2 (by rw [hwl]) (n := 4608) (by decide)
  have hosb : OwnSame (batchOwn a sb pt ct) st.data.dmem s3.data.dmem := b2.same.trans o3
  have hperm : (kbOf a pt ct pw).Perm ((pw, 24 * (a.rest.length + 1)) :: ((if ct = 0 then [] else [pt]) ++ taken)) := by
    unfold kbOf
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans (List.perm_append_singleton _ _)
  have hcb : cb ≠ 0 := by
    obtain ⟨⟨c, u, -, -, hc, -⟩, hcap, -⟩ := h.states
    rw [← usize_word hcap, usize_word u]
    omega
  have hsb : sb ∈ batchOwn a sb pt ct := List.mem_cons_self
  obtain ⟨⟨⟨c, u0, u8, u16, hlc, hbuf⟩, hpe⟩, hct, hps⟩ := h.point
  have hlct : a.point.length ≤ ct := by rwa [← usize_word hct, usize_word u0]
  have hbct : ct < 2 ^ 63 ∧ pt.1 ≠ 0 ∧ pt.1.toNat % 8 = 0 := by rwa [← usize_word hct, usize_word u0]
  have hsz : 1560 ≤ sb.2 := by rw [h.states.2.2]; exact Nat.le_mul_of_pos_right 1560 (Nat.pos_of_ne_zero hcb)
  have hes := Eqs.ofOwn hosb (.inr ⟨sb, hsb, rfl, hsz⟩)
  have hw344 : OfrWord m0 344 (a.rest.length + 1) s3.data := ProverAsm.Bus.X64.wordAt_of_usizeAt hu
  have hw352 : OfrWord m0 352 pw.toNat s3.data := by
    obtain ⟨⟨_, -, v8, -⟩, -⟩ := hv
    have e8 : off (slot m0 openFrame 344) 8 = ofr m0 352 := slot_off m0 344 8
    rw [e8] at v8
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt v8
  have hw360 : OfrWord m0 360 (a.rest.length + 1) s3.data := by
    obtain ⟨⟨_, -, -, v16, -⟩, -⟩ := hv
    have e16 : off (slot m0 openFrame 344) 16 = ofr m0 360 := slot_off m0 344 16
    have hl : (powers (batchDraw a).1 (a.rest.length + 1)).length = a.rest.length + 1 := powers_len a
    rw [e16, hl] at v16
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt v16
  refine cont s3 σ'' pw hpc3 ⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hx ↦ hpn (List.mem_cons_of_mem _ hx), (List.nodup_cons.mp hnd).2⟩), ?_, ⟨hlct, hps⟩, hbct, hv.2, hw3⟩
    ⟨((h3.word hw360).word hw352).word hw344, fun b hb ↦ ?_, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ ⟨List.mem_cons_of_mem _ hsb, fun hx ↦ ?_, ⟨h.states.2.2, hcb⟩, ?_, ?_, ?_⟩ hr3
  · refine (Eqs.ofOwn hosb ?_).es hpe
    by_cases h0 : ct = 0
    · exact .inl (by omega)
    · exact .inr ⟨pt, List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [ite_eq_right h0]; exact List.mem_singleton_self _)), rfl, by rw [hps h0]; omega⟩
  · exact (List.mem_cons.mp (hperm.mem_iff.mp hb)).elim (fun e ↦ e ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  · exact (List.mem_cons.mp (hperm.mem_iff.mp hx)).elim (fun e ↦ hpn (e ▸ hsb)) (List.nodup_cons.mp hnd).1
  · exact (hes.mono (by decide)).wordAt (ProverAsm.Bus.X64.wordAt_of_usizeAt hct)
  · exact (hes.sub (by decide)).wordAt (ProverAsm.Bus.X64.wordAt_of_usizeAt u8)
  · exact (hes.sub (by decide)).wordAt (ProverAsm.Bus.X64.wordAt_of_usizeAt u16)

end

#guard_axioms to_powers

end

end ProverAsm.Whir.Open.Target
