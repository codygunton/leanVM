module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Insert.GrowCal
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Index::insert`'s growth: the old tags' `free` and the empty table (x86-64)

After `calloc(2 n, 1)` (`78`, `cC`), the code stops when `calloc` failed, else frees the old tags
(`free`, back at `86`, `fC`), writes the new tags' header and the length `0`, and enters the
re-insertion loop (`100`, `rC`) at the first old slot, the `Index` the empty table of `2 n` slots
(`Index.regrow t 0`) in the new blocks (`hN`).

- `FI`: at `86`, the new blocks tracked and live, the old tags given back.
- `RI i`: the growth after the first `i` old slots, `Index.regrow t i`, at the `Index`; `PR`, `PJ` and
  `PK`: at `100` (old slot `i` in region `5`), `106` (after slot `i`'s re-insertion) and `107`.
- `tags_edge`: from `78` to a stop or `86`. `empty_edge`: from `86` to `100`.
-/

namespace ProverX64V3Clmul.Hints.Insert

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

@[expose] public section

/-- The new blocks' header. -/
abbrev hN (g : Nat → BitVec 64) : IndexHdr := ⟨g 29, g 33⟩

/-- The live blocks once the old tags are given back. -/
abbrev QF (σ : RtState) (hc : IndexHdr) (t : Index) (g : Nat → BitVec 64) : RtState → Prop :=
  LS σ [(hc.tags, t.slots.size)] [nblk g t, tblk g t]

/-- The tracked blocks once the old tags are given back: the new blocks, the old slots. -/
abbrev bF (hc : IndexHdr) (t : Index) (g : Nat → BitVec 64) : List Region :=
  [tblk g t, nblk g t, (hc.slots, 16 * t.slots.size)]

/-- At `86`, after the old tags' `free`: the new slots zero, the new tags zero, the slots' header
new; the old slots in ghost `34`, their capacity in ghost `37`. -/
structure FI [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  n : g 21 = BitVec.ofNat 64 t.slots.size
  n58 : t.slots.size < 2 ^ 58
  s34 : g 34 = hc.slots
  s37 : g 37 = BitVec.ofNat 64 t.slots.size
  gc : GC rt S σ hc t m0 (QF σ hc t g) (bF hc t g) d
  zero : ∀ i < 2 * t.slots.size, SlotAt d.dmem (g 29 + BitVec.ofNat 64 (16 * i)) (0, 0)
  tags : BytesAt d.dmem (g 33) (List.replicate (2 * t.slots.size) 0)
  hdr : VecHdrAt d.dmem (aOf m0) ⟨BitVec.ofNat 64 (2 * t.slots.size), g 29⟩ (2 * t.slots.size)

/-- **The re-insertion after `i` old slots**: `Index.regrow t i` at the `Index`, in the new blocks. -/
structure RI [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (i : Nat) : Prop where
  n : g 21 = BitVec.ofNat 64 t.slots.size
  n58 : t.slots.size < 2 ^ 58
  s34 : g 34 = hc.slots
  s37 : g 37 = BitVec.ofNat 64 t.slots.size
  gc : GC rt S σ hc t m0 (QF σ hc t g) (bF hc t g) d
  idx : IndexAt d.dmem (aOf m0) (hN g) (t.regrow i)

/-- At `100`: old slot `i` at offset ghost `35`, region `5` (ghost `36`). -/
def PR [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i < t.slots.size, g 35 = BitVec.ofNat 64 (16 * i) ∧ g 36 = g 34 + g 35 ∧
    RI rt S σ hc t m0 g d i

/-- At `106`, after old slot `i`'s re-insertion. -/
def PJ [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i < t.slots.size, g 35 = BitVec.ofNat 64 (16 * i) ∧ RI rt S σ hc t m0 g d (i + 1)

/-- At `107`, every old slot re-inserted. -/
def PK [Host] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RI rt S σ hc t m0 g d t.slots.size

end

public section

theorem hN_blocks (g : Nat → BitVec 64) (t : Index) :
    (hN g).blocks (2 * t.slots.size) = [nblk g t, tblk g t] := by
  simp only [IndexHdr.blocks, nblk, tblk]
  rw [show 16 * (2 * t.slots.size) = 32 * t.slots.size by omega]

/-- The growth before any old slot: the empty table. -/
theorem regrow_zero (t : Index) : t.regrow 0 = Index.empty (2 * t.slots.size) := by
  simp [Index.regrow]

/-- **The empty table of `N` slots** from its parts. -/
theorem indexAt_empty {d : DataMem} {a sl tg : BitVec 64} {N : Nat}
    (h0 : VecHdrAt d a ⟨BitVec.ofNat 64 N, sl⟩ N) (h1 : VecHdrAt d (a + 24#64) ⟨BitVec.ofNat 64 N, tg⟩ N)
    (h2 : WordAt d (a + 48#64) 8 0) (hz : ∀ i < N, SlotAt d (sl + BitVec.ofNat 64 (16 * i)) (0, 0))
    (ht : BytesAt d tg (List.replicate N 0)) : IndexAt d a ⟨sl, tg⟩ (Index.empty N) := by
  unfold IndexAt Index.empty
  simp only [Array.size_replicate]
  refine ⟨h0, h1, h2, fun i hi ↦ ?_, by simp, ?_⟩
  · rw [Array.getElem_replicate]; exact hz i hi
  · rw [Array.toList_replicate]; exact ht

/-- Two tracked blocks of the growth, a sublist in order, are apart. -/
theorem GC.blk_apart [Host] {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr}
    {t : Index} {m0 : MachineData} {Q : RtState → Prop} {bs : List Region} {d : MachineData}
    (gc : GC rt S σ hc t m0 Q bs d) {r r' : Region} (h : [r, r'].Sublist bs) :
    Apart r.1 r.2 r'.1 r'.2 :=
  (List.pairwise_pair (R := fun x y : Region ↦ Apart x.1 x.2 y.1 y.2)).mp (List.Pairwise.sublist h
    (List.pairwise_cons.mp (List.pairwise_cons.mp gc.apart.2).2).2)

/-- A tracked block is apart from the `Index`. -/
theorem GC.idx_apart [Host] {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr}
    {t : Index} {m0 : MachineData} {Q : RtState → Prop} {bs : List Region} {d : MachineData}
    (gc : GC rt S σ hc t m0 Q bs d) {r : Region} (h : r ∈ bs) :
    Apart (aOf m0) indexBytes r.1 r.2 :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp gc.apart.2).2).1 r h

/-- A tracked block does not wrap around. -/
theorem GC.blk_nw [Host] {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr}
    {t : Index} {m0 : MachineData} {Q : RtState → Prop} {bs : List Region} {d : MachineData}
    (gc : GC rt S σ hc t m0 Q bs d) {r : Region} (h : r ∈ bs) : r.1.toNat + r.2 ≤ 2 ^ 64 :=
  gc.apart.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

/-- Two regions apart, the first not empty, are not equal. -/
theorem ne_of_apart {r r' : Region} (h : Apart r.1 r.2 r'.1 r'.2) (hp : 0 < r.2) : r ≠ r' := by
  rintro rfl; unfold Apart at h; omega

theorem inRange_mono {b q : BitVec 64} {n n' : Nat} (h : n ≤ n') (hq : InRange b n q) :
    InRange b n' q := by
  unfold InRange at *; omega

/-- A byte of a range apart from another is not in it. -/
theorem not_in_of_apart {b b' : BitVec 64} {n n' : Nat} (h : Apart b n b' n')
    (hnw : b.toNat + n ≤ 2 ^ 64) (hnw' : b'.toNat + n' ≤ 2 ^ 64) {q : BitVec 64}
    (hq : InRange b n q) : ¬ InRange b' n' q := fun hq' ↦ by
  rw [Runtime.inRange_iff hnw] at hq
  rw [Runtime.inRange_iff hnw'] at hq'
  unfold Apart at h
  omega

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ σc : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat} {Q : RtState → Prop} {bs : List Region}

/-- **A byte of a base region of a growth cut** (the frame, the `Index`, a GOT slot) is in no
tracked block. -/
theorem gc_gap {c : Cut2} {g : Nat → BitVec 64} {d0 d : MachineData} (hrs : c.rs.take 5 = base5)
    (hB : B5 m0 g) (gc : GC rt S σ hc t m0 Q bs d) (ha : At rt S σ hc t m0 Q bs σc d) {r : Nat}
    (hr : r < 5) {b : BitVec 64} {n : Nat} (h : (c.envAt k g d0).regions[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬ InRegions bs (b + BitVec.ofNat 64 i) := by
  have G := gc.geo
  rcases base5_regions hrs hB hr h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, l, hl, rfl⟩
  · exact (gc.stk_apart (frame_stack G (inRange_off0 hi)).1).2
  · rintro ⟨x, hx, hq⟩
    exact not_in_of_apart (gc.idx_apart hx) G.a (gc.blk_nw hx) (inRange_off0 hi) hq
  · rintro ⟨x, hx, hq⟩
    exact ha.f.2.2.2.2.2.1.2.1 _ (ha.live x hx).1 l (syms_rt hl) i hi hq

/-- **A tracked block is off a callee's stack**, as `free` asks. -/
theorem gc_free_off {d : MachineData} (gc : GC rt S σ hc t m0 Q bs d) (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 insertFrame)
    {b : BitVec 64} {n : Nat} (hb : (b, n) ∈ bs) : ∀ i < n, ¬ scratchRet d S (b + BitVec.ofNat 64 i) := fun i hi hs ↦ by
  have hs0 := gc.pre.1.1.1; have htop := gc.pre.1.1.2.1
  have hIF : insertFrame = 80 := rfl
  have hrm : (rspOf d).toNat = (rspOf m0).toNat - insertFrame := by rw [hr]; exact toNat_sub_of_le (by omega)
  refine (gc.stk_apart (p := b + BitVec.ofNat 64 i) ?_).2 ⟨_, hb, inRange_off0 hi⟩
  rw [scratchRet_iff (by rw [hrm]; omega) (by rw [hrm]; omega), hrm] at hs
  rw [scratchRet_iff hs0 htop]
  omega

/-- A walk's writes in the frame's first `80` bytes keep the `Index` and the tracked blocks. -/
theorem walk0_keep {env : Env} {d d' : MachineData} (gc : GC rt S σ hc t m0 Q bs d)
    (h0 : env.regions[0]? = some (rspOf m0 - 80#64, 88))
    (hso : SameOutside d.dmem d'.dmem (InLim env lim0)) {q : BitVec 64}
    (hq : InRange (aOf m0) indexBytes q ∨ InRegions bs q) : d'.dmem.get? q = d.dmem.get? q :=
  hso q fun hl ↦ by
    have h := gc.stk_apart (scratch_ret (frame_wr h0 gc.pre.1.1.1 hl))
    exact hq.elim h.1 h.2

/-- The `Index`'s tags header words, read from region `1` at the `Index`. -/
theorem tags_loads {env : Env} (hb : env.base 1 = aOf m0) {c p : BitVec 64} {len : Nat}
    (h : VecHdrAt env.mem0 (aOf m0 + 24#64) ⟨c, p⟩ len) :
    env.load 1 24 8 = c ∧ env.load 1 32 8 = p := by
  obtain ⟨h24, h32, -, -⟩ := h
  refine ⟨?_, ?_⟩
  · rw [load_of_wordAt (by rw [hb]; exact h24), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [load_of_wordAt (by rw [hb, ← addr_add _ 24 8]; exact h32), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]

/-- **The old tags' `free`**: from `78`, a stop (no tags block), or `86` (`FI`). -/
theorem tags_edge (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hSb : C.rt.budget ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) cC (PC C.rt S σ hc t m0) g st) :
    Eventually C.tr (fun st' ↦ AllocAbort st' ∨
      ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) fC (FI C.rt S σ hc t m0) g' st') st := by
  obtain ⟨hpre, h21, h58, -, h34, h37, -, hnull, hci⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have hb1 : (cC.envAt k g st.data).base 1 = aOf m0 := by rw [← hB.a]; rfl
  have hr0 : (cC.envAt k g st.data).regions[0]? = some (rspOf m0 - 80#64, 88) := by
    rw [← hB.f]; rfl
  have h33 : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 33) (.var 33)) (.lit 0)).eval
      (cC.envAt k g st.data) = b → b = false → g 33 ≠ 0 := fun b h hb ↦ by
    subst hb
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne] at h
    exact h
  refine At2.walkE hC.toOk hp hA (cut_in (c := cC) hC hac hpre rfl (by decide) (by decide) hB (fun b n h ↦ by cases h)) wC ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ (stop_leaf hC hp hA rfl (fun i hi ↦ by rw [hB.f]; exact hac.frame hC hpre.1.1.1 hpre.1.1.2.1 (by omega))
        hm wC_S0_rsp s181 hpc).monoR fun _ h ↦ .inl (.of_raw h.1 (fun h0 ↦
          let ⟨_, hv, hne⟩ := s181_rdi; hne ((h.2 _ hv).symm.trans h0)) (hnull (by
            have h := hcs.1
            simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
            exact h))),
      fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · -- The old tags' capacity is `n`, never `0`.
    exfalso
    have ci := hci (h33 _ hcs.2.1 rfl)
    have hN := two_le_size ci.gc.pre.2.2.2.1
    have h := hcs.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, (tags_loads hb1 ci.otags).1, beq_iff_eq,
      low_W64] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have ci := hci (h33 _ hcs.2.1 rfl)
    have G := ci.gc.geo
    have hN := two_le_size ci.gc.pre.2.2.2.1
    have hIB : indexBytes = 56 := rfl
    have hhso := hm.sameOutside_within hA.wf wC_S2_writes
    have gc1 := GC.walk hA ci.gc rfl hB (w := 0) (fun b n h ↦ by cases h) hm wC_S2_writes
      (by decide)
    obtain ⟨σc, ha⟩ := gc1.at
    have hr1 : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 insertFrame := by
      show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ wC_S2_rsp]
      show (cC.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hr0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hrdi : reg st'.data .rdi = hc.tags := by
      show st'.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ wC_S2_rdi]
      exact (tags_loads hb1 ci.otags).2
    have hmT : (hc.tags, t.slots.size) ∈ tblk g t :: nblk g t :: hc.blocks t.slots.size :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..)))
    have hlive := ha.live _ hmT
    have hpre1 := gc_pre gc1 ha hr1
    -- The blocks apart from the old tags, as numbers.
    have hnT : Apart (g 29) (32 * t.slots.size) hc.tags t.slots.size :=
      gc1.blk_apart (r := nblk g t) (r' := (hc.tags, t.slots.size))
        (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil))))
    have htT : Apart (g 33) (2 * t.slots.size) hc.tags t.slots.size :=
      gc1.blk_apart (r := tblk g t) (r' := (hc.tags, t.slots.size))
        (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ .slnil))))
    have hnwN := gc1.blk_nw (r := nblk g t) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hnwT := gc1.blk_nw (r := tblk g t) (List.mem_cons_self ..)
    have hnwO := gc1.blk_nw hmT
    refine Eventually.monoR (At2.callR hA hm hpc (hC.free S hSb σc t.slots.size)
      ⟨⟨hpre1, by rw [hrdi]; exact hlive.1, by rw [hrdi]; exact gc_free_off gc1 hr1 hmT, (by call_rule hm.df.trans ci.gc.df),
          fun q _ ↦ hC.thaw _ q⟩,
        hac.stk.below hr1 (Nat.le_refl _) hpre.1.1.1 hpre.1.1.2.1⟩ rfl (σ := [])
      (res := []) (resM := []) (p := 5) (lim := lim0) (clim := []) (cp := [])
      (H' := HG S σ m0 hc t) (P' := FI C.rt S σ hc t m0)
      (Rc := fun a ↦ σc.own a ∨ scratch st'.data S a ∨ InRange hc.tags t.slots.size a ∨
        (st'.data.dmem.get? a).isNone)
      ok_wC_F fun st2 ⟨⟨σ', hfp⟩, hdf2⟩ ↦ ?_) fun _ h ↦ .inr ⟨_, h⟩
    rw [hrdi] at hfp
    rcases hfp with ⟨⟨h0, -⟩ | ⟨-, hpost, hl⟩, hhkF⟩
    · exact absurd h0 (hpre1.2.2.1.2.2 _ hlive.1).2.2.1
    have hgT : ∀ q, InRegions (tblk g t :: nblk g t :: hc.blocks t.slots.size) q →
        InRange hc.tags t.slots.size q → InRegions (hc.blocks t.slots.size) q := fun q _ hq ↦
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq⟩
    -- Memory kept from `78`: the `Index` and the tracked blocks but the old tags.
    have hkeep : ∀ q, InRange (aOf m0) indexBytes q ∨
        InRegions (tblk g t :: nblk g t :: hc.blocks t.slots.size) q →
        ¬ InRange hc.tags t.slots.size q → st2.data.dmem.get? q = st.data.dmem.get? q :=
      fun q hq hg ↦ (gc_keep gc1 ha hr1 hpost hq hg).trans (walk0_keep ci.gc hr0 hhso hq)
    have hlv : ∀ b ∈ σc.live, b ≠ (hc.tags, t.slots.size) → b ∈ σ'.live := fun b hb hne ↦ by
      rw [hl, mem_erase_iff ha.f.2.2.1.2.1 (fun h ↦ by unfold Apart at h; dsimp only at h; omega)]
      exact ⟨hb, hne⟩
    have hIT : ∀ q, InRange (aOf m0) indexBytes q → ¬ InRange hc.tags t.slots.size q := fun q hq ↦
      not_in_of_apart (show Apart (aOf m0) 56 hc.tags t.slots.size by unfold Apart; have := G.a_t; omega) G.a G.t hq
    have hST : Apart hc.slots (16 * t.slots.size) hc.tags t.slots.size := G.sl_t
    have hneN : nblk g t ≠ (hc.tags, t.slots.size) := ne_of_apart hnT (by dsimp only; omega)
    have hneT : tblk g t ≠ (hc.tags, t.slots.size) := ne_of_apart htT (by dsimp only; omega)
    refine ⟨gc_eff (c := cC) rfl (by decide) hB (fun b n h ↦ by cases h) gc1 ha hr1 hpost
        (fun a h ↦ ⟨h, .inl (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩)⟩)
        (fun a h ↦ .inl (.inr (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩)))
        (fun r b n hb i hi h ↦ ?_),
      (fun c hcp ↦ by cases hcp), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq), fun a h ↦ ?_, ?_⟩
    · have hr5 : r < 5 := by
        have := regions_lt (B := cC.toCut) hb
        exact this
      exact gc_gap (c := cC) rfl hB gc1 ha hr5 hb hi ⟨_, hmT, h⟩
    · rcases h with h | h
      · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) cov_CF
          (by rwa [List.append_nil] at h))
      · exact .inr (.inl h)
    · -- `FI` after the call.
      refine ⟨h21, h58, h34, h37, gc_after (hh := hhkF) gc1 ha hr1 hpost (fun _ h ↦ h) hdf2
          (fun _ h ↦ .inr (.inr (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩)))
          (fun x ↦ ?_) (gc_live_after ha hpost (fun x hx ↦ ?_) fun x hx ↦ ?_)
          (gc_no_after ha hpost hIT) (gc_map_after ha hpost hIT) (fun q ⟨x, hx, hq⟩ ↦ gc1.src q ⟨x, ?_, hq⟩)
          (disjoint_sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
            (List.nil_sublist _)))))) gc1.apart)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (fun q hq ↦ not_in_of_apart hST G.sl G.t hq),
        fun i hi ↦ SlotAt.of_agree (ci.zero i hi) fun jj hjj ↦ ?_,
        BytesAt.of_agree ci.tags fun i hi ↦ ?_,
        VecHdrAt.of_agree ci.hdr fun q hq ↦ hkeep q (.inl (inRange_mono (by decide) hq)) ?_⟩
      · -- The live blocks.
        rw [hl, mem_erase_iff ha.f.2.2.1.2.1 (fun h ↦ by unfold Apart at h; dsimp only at h; omega),
          ha.q x]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true]
        constructor
        · rintro ⟨h | h | h, hne⟩
          · exact .inl ⟨h, hne⟩
          · exact .inr (.inl h)
          · exact .inr (.inr h)
        · rintro (⟨h, hne⟩ | h | h)
          · exact ⟨.inl h, hne⟩
          · exact ⟨.inr (.inl h), h ▸ hneN⟩
          · exact ⟨.inr (.inr h), h ▸ hneT⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        refine hlv x ?_ ?_
        · rcases hx with rfl | rfl | rfl
          · exact (ha.live _ (List.mem_cons_self ..)).1
          · exact (ha.live _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
          · exact (ha.live _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_self ..)))).1
        · rcases hx with rfl | rfl | rfl
          · exact hneT
          · exact hneN
          · exact ne_of_apart hST (by dsimp only; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · have hq : InRange (g 29) (32 * t.slots.size)
            (g 29 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 jj) := inRange_off (by omega)
        exact hkeep _ (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq⟩)
          (not_in_of_apart hnT hnwN hnwO hq)
      · have hq : InRange (g 33) (2 * t.slots.size) (g 33 + BitVec.ofNat 64 i) :=
          inRange_off0 (by simpa using hi)
        exact hkeep _ (.inr ⟨_, List.mem_cons_self .., hq⟩) (not_in_of_apart htT hnwT hnwO hq)
      · exact not_in_of_apart (show Apart (aOf m0) 56 hc.tags t.slots.size by
          unfold Apart; have := G.a_t; omega) G.a G.t (inRange_mono (by decide) hq)

end

end ProverX64V3Clmul.Hints.Insert
