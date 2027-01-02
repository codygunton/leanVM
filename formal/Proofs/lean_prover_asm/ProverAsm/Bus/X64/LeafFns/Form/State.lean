module

public import ProverAsm.Bus.X64.LeafFns.Form.Cuts
public import ProverAsm.Bus.X64.LeafFns.Form.Model
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# `leaf::accumulate_form`: a call, and its state between two cuts

- `pa`: the call; `Fy`: what the precondition says of memory; `fy`: from `AccumulatePre`;
- `HdF h pp0 cap0 f`: the ghosts of the form's words, `f` the model's form so far, and its coefficients and products in their buffers;
- `blF h`: the products' block and the coefficients'.
-/

namespace ProverAsm.Bus.X64.LeafFns.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks inRegions_nil inRegions_append inRegions_perm live_apart vblk leafWord apart_no_byte scratchRet_of_scratch)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Balance (Coord BusForm)
open ProverAsm.Bus.X64.Balance (toLC)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt e_usize usize_e)
open ProverAsm.Bus.X64.LeafFns.Push (RO off_byte notNone mem_buf buf_mem mappedE usize_unique' off_off)
open ProverAsm.Bus.X64.LeafFns.Add (ofNat_toNat_lt)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The range that the call writes: the form. -/
def wlF (m : MachineData) : List Blk := [(reg m .rcx, 72)]

/-- The call. -/
def pa (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (gv r0 : List Blk) : Pm := ⟨rt, S, 80, σ, m, wlF m, gv, r0⟩

/-- **What the precondition says of memory.** -/
structure Fy [Kraken.Labels] (z : Pm) (inputs : BitVec 64 → Prop) : Prop where
  ok : z.Ok
  w : ∀ a, InRange (reg z.m0 .rsi) 24 a → RO z a
  c : ∀ a, inputs a → (z.m0.dmem.get? a).isSome → RO z a
  ro : ∀ r ∈ accumulateRodata, ∀ a, InRange r.1 r.2 a → RO z a

/-- A coordinate's tag. -/
def tagC (c : Coord) : Nat := Push.tagC (toLC c)

/-- **The form's ghosts**, and its buffers. `pp0`, `cap0` are the products' buffer and its capacity at the entry: a buffer with no room is that one. -/
structure HdF (h : Hd) (pp0 : BitVec 64) (cap0 : Nat) (f : BusForm) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  hd : HdOk h f
  buf : BufOk (g 40) (g 30).toNat f.prods.length
  cc : g 60 = BitVec.ofNat 64 h.cc
  cp : g 61 = h.cp
  n : g 62 = BitVec.ofNat 64 h.n
  len : g 33 = BitVec.ofNat 64 f.prods.length
  k : ∀ l < 3, g (53 + l) = BitVec.ofNat 64 (limbW f.constant l)
  es : Es d h.cp f.coeffs
  prs : Prs d (g 40) f.prods
  same : (g 30).toNat = 0 → g 40 = pp0 ∧ cap0 = 0

/-- The blocks: the products' buffer, the coefficients'. -/
def blF (h : Hd) (g : Nat → BitVec 64) : List Blk := vblk (g 40) 40 (g 30).toNat ++ vblk h.cp 24 h.n

/-- What the call did, `f` the model's form. -/
def Did [Host] (rt : Runtime) (S : Nat) (σ : RtState) (h : Hd) (pp : BitVec 64) (cap : Nat) (f : BusForm) (m m' : MachineData) : Prop :=
  ∃ σ2 came, Eff rt S σ σ2 (InRegions (wlF m)) (vblk pp 40 cap ++ vblk h.cp 24 h.n) came m m' ∧
    ∃ pp' cap', came = vblk pp' 40 cap' ++ vblk h.cp 24 h.n ∧ FormAt m'.dmem (reg m .rcx) h pp' cap' f ∧ (cap' = 0 → pp' = pp ∧ cap = 0)

/-- Where the function ends. -/
def Done [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (h : Hd) (pp : BitVec 64) (cap : Nat) (f : BusForm)
    (st1 : MachineState) : Prop :=
  (st1.pc = retOf m ∧ rspOf st1.data = rspOf m + 8#64 ∧ Did rt S σ h pp cap f m st1.data) ∨ Stp st1

end

public section

/-! ## Lists of blocks -/

theorem two_mem {l : List Blk} {a b : Blk} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : ∃ r, l.Perm (a :: b :: r) :=
  ⟨_, (List.perm_cons_erase ha).trans ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hne)).mpr hb)).cons a)⟩

theorem live_two {l : List Blk} {p q : BitVec 64} {s t c n : Nat} (hp : c = 0 ∨ (p, s * c) ∈ l) (hq : n = 0 ∨ (q, t * n) ∈ l)
    (hne : 0 < c → 0 < n → (p, s * c) ≠ (q, t * n)) : ∃ r, l.Perm ((vblk p s c ++ vblk q t n) ++ r) := by
  rcases Nat.eq_zero_or_pos c with rfl | h1
  · rcases Nat.eq_zero_or_pos n with rfl | h2
    · exact ⟨l, .rfl⟩
    · exact ⟨_, by rw [vblk_pos h2]; exact List.perm_cons_erase (hq.resolve_left (by omega))⟩
  · rcases Nat.eq_zero_or_pos n with rfl | h2
    · exact ⟨_, by rw [vblk_pos h1]; exact List.perm_cons_erase (hp.resolve_left (by omega))⟩
    · rw [vblk_pos h1, vblk_pos h2]
      exact two_mem (hp.resolve_left (by omega)) (hq.resolve_left (by omega)) (hne h1 h2)

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {c : Coord} {w : E} {base : Nat} {f : BusForm} {h : Hd} {pp pp0 : BitVec 64} {cap cap0 : Nat} {inputs : BitVec 64 → Prop}

/-- **From the precondition.** -/
theorem fy (hpre : AccumulatePre rt S σ c w base f pp cap inputs m) (hS : 80 ≤ S) : ∃ h r0, FormAt m.dmem (reg m .rcx) h pp cap f ∧
    Fy (pa rt (S + 80 * coordHeight c) σ m (vblk pp 40 cap ++ vblk h.cp 24 h.n) r0) inputs := by
  obtain ⟨hcall, hrt, hc, hin, hw, -, hform, hpp, hcap, hlive, hlt, hlc, htab, hjt, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hpre
  obtain ⟨cc, cp, hcp, hF⟩ := formAt_of hform hpp hcap hlt
  have hcw := hF.cp_word
  simp only at hcw
  rw [hcw] at hlc h1 h2 h4 h5
  rw [List.append_assoc] at h1 h2 h4
  refine ⟨⟨cc, cp, f.coeffs.size⟩, ?_⟩
  have byte : ∀ r ∈ [(reg m .rcx, 72), (reg m .rsi, 24)] ++ (bufBlock pp 40 cap ++ bufBlock cp 24 f.coeffs.size), ∀ a, InRange r.1 r.2 a →
      ¬ scratchRet m (S + 80 * coordHeight c) a ∧ ¬ σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := fun r hr a ha ↦ by
    obtain ⟨g1, g2, g3⟩ := h1 r hr
    refine ⟨off_byte hrt.1 g1 ha, ?_, fun l hl i hi e ↦ g3 l hl i hi (e ▸ ha)⟩
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    exact g2 i hi
  have gvO : ∀ a, InRegions (vblk pp 40 cap ++ vblk cp 24 f.coeffs.size) a → ¬ scratchRet m (S + 80 * coordHeight c) a := fun a ⟨b, hb, ha⟩ ↦
    (byte b (List.mem_append_right _ hb) a ha).1
  have pw := List.pairwise_append.mp h2
  have noBuf : ∀ r ∈ [(reg m .rcx, 72), (reg m .rsi, 24)], ∀ a, InRange r.1 r.2 a → ¬ InRegions (vblk pp 40 cap ++ vblk cp 24 f.coeffs.size) a :=
    fun r hr a ha ⟨b, hb, hx⟩ ↦ apart_no_byte (h1 r (List.mem_append_left _ hr)).1.1 (h1 b (List.mem_append_right _ hb)).1.1 (pw.2.2 r hr b hb) ha hx
  have pcs : Apart (reg m .rcx) 72 (reg m .rsi) 24 := by
    have hp := pw.1
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hp
    exact hp.1
  have nw : ∀ r ∈ [(reg m .rcx, 72), (reg m .rsi, 24)], NoWrap r.1 r.2 := fun r hr ↦ (h1 r (List.mem_append_left _ hr)).1.1
  have hsc : ∀ {a}, scratch m (S + 80 * coordHeight c) a → scratchRet m (S + 80 * coordHeight c) a := scratchRet_of_scratch
  obtain ⟨r0, hl⟩ : ∃ r0, σ.live.Perm ((vblk pp 40 cap ++ vblk cp 24 f.coeffs.size) ++ r0) := live_two hlive hlc fun c1 c2 e ↦ by
    have := (List.pairwise_append.mp pw.2.1).2.2 (pp, 40 * cap) (by
      show _ ∈ vblk pp 40 cap; rw [vblk_pos c1]; exact List.mem_singleton_self _) (cp, 24 * f.coeffs.size) (by
      show _ ∈ vblk cp 24 f.coeffs.size; rw [vblk_pos c2]; exact List.mem_singleton_self _)
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    unfold Apart at this
    simp only [e1] at this
    omega
  have hmap : Mapped m.dmem (reg m .rcx) 72 := fun i hi ↦ by
    have fld : ∀ {o v}, UsizeAt m.dmem (off (reg m .rcx) o) v → o ≤ i → i < o + 8 → (m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)).isSome :=
      fun hu h1 h2 ↦ Push.field_mapped h1 h2 fun j hj ↦ Push.UsizeAt.mapped' hu hj
    rcases Nat.lt_or_ge i 8 with g | g
    · exact Push.UsizeAt.mapped' hF.w0 g
    rcases Nat.lt_or_ge i 16 with g1 | g1
    · exact fld hF.w1 g (by omega)
    rcases Nat.lt_or_ge i 24 with g2 | g2
    · exact fld hF.w2 g1 (by omega)
    rcases Nat.lt_or_ge i 32 with g3 | g3
    · exact fld hF.w3 g2 (by omega)
    rcases Nat.lt_or_ge i 40 with g4 | g4
    · exact fld hF.w4 g3 (by omega)
    rcases Nat.lt_or_ge i 48 with g5 | g5
    · exact fld hF.w5 g4 (by omega)
    · have := mappedE hF.k (i - 48) (by omega)
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 48 + (i - 48) = i by omega] at this
  have wls : ∀ a, InRegions (wlF m) a → InRange (reg m .rcx) 72 a := fun a ⟨b, hb, ha⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hb
    exact ha
  refine ⟨r0, hF, ⟨hrt, (by omega : 80 ≤ S + 80 * coordHeight c), hcall.df, base_align (F := 80) hrt.1 (by omega) hcall.align (by decide), hl, fun a ha ↦ ?_, gvO⟩,
    fun a ha ↦ ?_, fun a ha hm ↦ ?_, fun r hr a ha ↦ ?_⟩
  · have hx := wls a ha
    have hs : (m.dmem.get? a).isSome := by
      obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact hmap i hi
    obtain ⟨b1, b2, b3⟩ := byte (reg m .rcx, 72) (.head _) a hx
    exact ⟨hs, fun h ↦ h.elim b2 fun h ↦ h.elim (notNone hs) (noBuf _ (.head _) a hx), b1, b3⟩
  · obtain ⟨b1, b2, -⟩ := byte (reg m .rsi, 24) (.tail _ (.head _)) a ha
    have hs : (m.dmem.get? a).isSome := by
      obtain ⟨i, hi, rfl⟩ := range_offset ha
      exact mappedE hw i hi
    exact ⟨hs, fun h ↦ h.elim b2 fun h ↦ h.elim (notNone hs) (noBuf _ (.tail _ (.head _)) a ha), fun h ↦ h.elim (fun h ↦ b1 (hsc h)) fun h ↦
      apart_no_byte (b := (reg m .rcx, 72)) (b' := (reg m .rsi, 24)) (nw _ (.head _)) (nw _ (.tail _ (.head _))) pcs (wls a h) ha, b1⟩
  · obtain ⟨b1, b2, b3, b4, b5⟩ := h5 a ha
    exact ⟨hm, fun h ↦ h.elim b1 fun h ↦ h.elim (notNone hm) fun h ↦ (inRegions_append.mp h).elim (fun h ↦ b4 (mem_buf h)) fun h ↦ b5 (mem_buf h),
      fun h ↦ h.elim (fun h ↦ b2 (hsc h)) fun h ↦ b3 (wls a h), b2⟩
  · obtain ⟨g1, g2, -⟩ := h3 r hr
    have hs : (m.dmem.get? a).isSome := by
      obtain ⟨i, hi, rfl⟩ := range_offset ha
      simp only [accumulateRodata, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · show (m.dmem.get? ((Kraken.label! accumulateTable.1).toBitVec + _)).isSome
        rw [htab.1 i hi]; rfl
      · exact hjt.1 i hi
    have hoff : ∀ r' ∈ [(reg m .rcx, 72), (reg m .rsi, 24)] ++ (bufBlock pp 40 cap ++ bufBlock cp 24 f.coeffs.size), ¬ InRange r'.1 r'.2 a := fun r' hr' hx ↦
      apart_no_byte g1.1 (h1 r' hr').1.1 (h4 r hr r' hr') ha hx
    refine ⟨hs, fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ h.elim (notNone hs) fun ⟨b, hb, hx⟩ ↦ hoff b (List.mem_append_right _ hb) hx,
      fun h ↦ h.elim (fun h ↦ off_byte hrt.1 g1 ha (hsc h)) fun h ↦ hoff _ (.head _) (wls a h), off_byte hrt.1 g1 ha⟩
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    exact g2 i hi h

/-! ## Between the cuts -/

/-- **Coefficients in a memory that keeps their buffer.** -/
theorem es_keep {d d' : DataMem} (hs : f.coeffs.size = h.n) (ha : Es d h.cp f.coeffs) (hk : ∀ a, InRegions (vblk h.cp 24 h.n) a → d'.get? a = d.get? a) :
    Es d' h.cp f.coeffs := fun i hi j hj ↦ by
  have hj' : j < 24 := by rw [Push.eBytes_length] at hj; exact hj
  refine (hk _ (buf_mem ?_)).trans (ha i hi j hj)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_base (by omega)

/-- A product at another place with the same bytes. -/
theorem prAt_move {d d' : DataMem} {a b : BitVec 64} {q : Nat × Nat × E} (hq : PrAt d a q) (hk : ∀ i < 40, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    PrAt d' b q := by
  have by' : ∀ {o n}, o + n ≤ 40 → ∀ i < n, d'.get? (off b o + BitVec.ofNat 64 i) = d.get? (off a o + BitVec.ofNat 64 i) := fun {o n} ho i hi ↦ by
    rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk _ (by omega)
  have u : ∀ {o v}, o + 8 ≤ 40 → UsizeAt d (off a o) v → UsizeAt d' (off b o) v := fun {o v} ho hu ↦ ⟨hu.1, fun i hi ↦ by
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    exact (by' ho i hi8).trans (hu.2 i hi)⟩
  have z : ∀ x : BitVec 64, off x 0 = x := BitVec.add_zero
  refine ⟨z b ▸ u (o := 0) (by decide) ((z a).symm ▸ hq.1), u (by decide) hq.2.1, fun i hi ↦ ?_⟩
  have hi24 : i < 24 := by rw [Push.eBytes_length] at hi; exact hi
  exact (by' (o := 16) (n := 24) (by decide) i hi24).trans (hq.2.2 i hi)

/-- **Products in a memory that keeps their buffer.** -/
theorem prs_keep {d d' : DataMem} {ps : List (Nat × Nat × E)} (hle : ps.length ≤ cap) (ha : Prs d pp ps) (hk : ∀ a, InRegions (vblk pp 40 cap) a → d'.get? a = d.get? a) :
    Prs d' pp ps := fun i hi ↦ prAt_move (ha i hi) fun j hj ↦ by
  refine hk _ (buf_mem ?_)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_base (by omega)

theorem HdF.keep {g : Nat → BitVec 64} {d d' : DataMem} (H : HdF h pp0 cap0 f g d) (hk : ∀ a, InRegions (blF h g) a → d'.get? a = d.get? a) : HdF h pp0 cap0 f g d' :=
  { H with
    es := es_keep H.hd.size H.es fun a ha ↦ hk a (inRegions_append.mpr (.inr ha))
    prs := prs_keep H.buf.le H.prs fun a ha ↦ hk a (inRegions_append.mpr (.inl ha)) }

/-- The form's ghosts in other ghosts. -/
theorem HdF.congr {g g' : Nat → BitVec 64} {d : DataMem} (H : HdF h pp0 cap0 f g d) (hg : ∀ j ∈ [60, 61, 62, 30, 40, 33, 53, 54, 55], g' j = g j) : HdF h pp0 cap0 f g' d := by
  have e30 := hg 30 (by decide)
  have e40 := hg 40 (by decide)
  refine ⟨H.hd, by rw [e30, e40]; exact H.buf, (hg 60 (by decide)).trans H.cc, (hg 61 (by decide)).trans H.cp, (hg 62 (by decide)).trans H.n, (hg 33 (by decide)).trans H.len,
    fun l hl ↦ ?_, H.es, by rw [e40]; exact H.prs, by rw [e30, e40]; exact H.same⟩
  rw [hg (53 + l) (by interval_cases l <;> decide)]
  exact H.k l hl

theorem blF_congr {g g' : Nat → BitVec 64} (h30 : g' 30 = g 30) (h40 : g' 40 = g 40) : blF h g' = blF h g := by unfold blF; rw [h30, h40]

/-- **A coordinate, a word or a scalar read from the inputs** at a cut: the regions' bases. -/
theorem regs_at {t i ret : Nat} {op : List (Nat × Nat)} {rg : List (Reg64 × Sym)} {ws : List Write} {bl : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtO (pa rt S σ m gv r0) k 6 [1] (mk t i ret op rg ws) bl P g st) :
    let R := (mk t i ret op rg ws).regions g
    R[0]? = some ((pa rt S σ m gv r0).base, 88) ∧ R[1]? = some (reg m .rcx, 72) ∧ R[2]? = some (reg m .rsi, 24) ∧ R[3]? = some (reg m .rdi, sz t) := by
  have e : ∀ r : Reg64, g r.idx = reg m r := hA.fixed.regs
  refine ⟨?_, ?_, ?_, ?_⟩
  · show some (g 17, 88) = _; rw [AtO.base0 hA]
  · show some (g Reg64.rcx.idx, 72) = _; rw [e]
  · show some (g Reg64.rsi.idx, 24) = _; rw [e]
  · show some (g Reg64.rdi.idx, sz t) = _; rw [e]

/-- **`w`'s limbs**, loaded. -/
theorem w_loads (F : Fy (pa rt S σ m gv r0) inputs) (hw : BytesAt m.dmem (reg m .rsi) w.toBytes) {bl op : List Blk} {P : DataMem → Prop} {σ1 : RtState} {d : MachineData}
    (H : HeldO (pa rt S σ m gv r0) bl op P σ1 d) {env : Env} (he : env.mem0 = d.dmem) (hb : env.base 2 = reg m .rsi) :
    ∀ l < 3, (wS l).eval env = BitVec.ofNat 64 (limbW w l) := fun l hl ↦ by
  refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize (e_usize (x := w) ?_ hl)
  rw [he, hb]
  intro i hi
  have hr := F.w (reg m .rsi + BitVec.ofNat 64 i) (inRange_base (by rw [Push.eBytes_length] at hi; exact hi))
  exact (H.same hr.2.1 hr.2.2.1).trans (hw i hi)

/-- **The coordinate** in a memory of the call. -/
theorem coord_now (F : Fy (pa rt S σ m gv r0) inputs) (hin : ∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → Balance.CoordAt d (reg m .rdi) c)
    {bl op : List Blk} {P : DataMem → Prop} {σ1 : RtState} {d : MachineData} (H : HeldO (pa rt S σ m gv r0) bl op P σ1 d) : Balance.CoordAt d.dmem (reg m .rdi) c := by
  obtain ⟨d', h1, h2⟩ := Push.inputs_now (fun d hd ↦ ProverAsm.Bus.X64.Balance.coordAt_toLC c (hin d hd)) (d := d.dmem) fun q hq hs ↦
    H.same (F.c q hq hs).2.1 (F.c q hq hs).2.2.1
  exact coordAt_of c (Push.TCoordAt.mono h1 _ _ h2)

/-! ## A part of a block opens -/

/-- **A part of a live block**: an open range; the other bytes of the block are not in it, nor are those of another block. -/
theorem part_open {z : Pm} {l1 l2 op : List Blk} {P : DataMem → Prop} {σ1 : RtState} {d : MachineData} {b : Blk} {o n : Nat}
    (H : HeldO z (l1 ++ l2) op P σ1 d) (h0 : 0 < n) (hle : o + n ≤ b.2) (hb : b ∈ l1 ++ l2) :
    OpIn (l1 ++ l2) [(off b.1 o, n)] ∧ (∀ j < b.2, j < o ∨ o + n ≤ j → ¬ InRegions [(off b.1 o, n)] (b.1 + BitVec.ofNat 64 j)) ∧
      (∀ a, InRegions [(off b.1 o, n)] a → InRange b.1 b.2 a) := by
  have hl := H.apart.2.2 b (H.block hb)
  have hw := hl.2.2.2.2.2
  have e : ∀ j < b.2, (b.1 + BitVec.ofNat 64 j).toNat = b.1.toNat + j := fun j hj ↦ NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have eo : (off b.1 o).toNat = b.1.toNat + o := e o (by omega)
  have hin : ∀ a, InRegions [(off b.1 o, n)] a → InRange b.1 b.2 a := fun a ⟨q, hq, ha⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hq
    have ha := (NativeRustcX64.Sym.inRange_iff (by show (off b.1 o).toNat + n ≤ _; omega)).mp ha
    simp only [eo] at ha
    exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
  refine ⟨⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun j hj hn ⟨q, hq, ha⟩ ↦ ?_, hin⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨h0, by unfold NoWrap; simp only [eo]; omega, fun a ha ↦ ⟨b, hb, hin a ⟨_, List.mem_singleton_self _, ha⟩⟩⟩
  · obtain rfl := List.mem_singleton.mp hq
    have ha := (NativeRustcX64.Sym.inRange_iff (by show (off b.1 o).toNat + n ≤ _; omega)).mp ha
    simp only [eo, e j hj] at ha
    omega

/-- The two lists of blocks share no byte. -/
theorem lists_apart {z : Pm} {l1 l2 op : List Blk} {P : DataMem → Prop} {σ1 : RtState} {d : MachineData} (H : HeldO z (l1 ++ l2) op P σ1 d) {a : BitVec 64}
    (h1 : InRegions l1 a) (h2 : InRegions l2 a) : False :=
  ProverAsm.Bus.X64.LayoutOf.Body.live_apart H.apart H.live h1 h2

end

#guard_axioms fy
#guard_axioms coord_now
#guard_axioms part_open

end ProverAsm.Bus.X64.LeafFns.Form
