module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Templates
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Model
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Templates

/-!
# A machine at the staging's templates, from what is known of it (x86-64)

Each way of the staging starts at a template read off the machine (`Vread`): the frame's, the
box's and the weights' words their variables, the variables those words' values. `atCut_stdT`:
the machine is at `stdT regs lits` when the regions are where `Geo` says (`GeoOk`), the registers
hold and the literal words hold. `atCut_T90` does the same for `run_group`'s prologue template
(`T90`, layout `lay`), the variables `Vlay`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Runtime (WordAt wordOf addrOf)

@[expose] public section

/-- Where the staging's regions are: the frame (RSP), the box, the block, the weight vectors. -/
structure Geo where
  F : BitVec 64
  box : BitVec 64
  blk : BitVec 64
  wb : ℕ → BitVec 64

/-- The word of `d` at `a`, as a 64-bit value. -/
def rd (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d a 8)

/-- **The variables read off memory `d`**: the frame's, the box's and the weights' words, the
weights' and the block's addresses, the packs `pk`. -/
def Vread (d : DataMem) (G : Geo) (pk : ℕ → ℕ → ℕ → BitVec 64) (i : Nat) : BitVec 64 :=
  if i < 788 then rd d (G.F + BitVec.ofNat 64 (8 * i))
  else if i < 4552 then rd d (G.box + BitVec.ofNat 64 (8 * (i - 788)))
  else if 5000 ≤ i ∧ i < 9800 then
    rd d (G.wb ((i - 5000) / 1600) + BitVec.ofNat 64 (8 * ((i - 5000) % 1600)))
  else if 9900 ≤ i ∧ i < 9903 then G.wb (i - 9900)
  else if i = 9903 then G.blk
  else if 20000 ≤ i ∧ i < 20640 then pk ((i - 20000) / 128) ((i - 20000) % 128 / 4) ((i - 20000) % 4)
  else 0

/-- The staging's regions placed by `G`, the constants at their labels. -/
def slayAt [Kraken.Labels] (G : Geo) : List (BitVec 64 × Nat) :=
  [(G.F, 6304), (G.box, 30112), (G.wb 0, 12800), (G.wb 1, 12800), (G.wb 2, 12800), (G.blk, 102400)] ++
    lcpiNs.map fun n ↦ (addrOf (lcpi n), lcpiSize n)

/-- **The staging's regions in memory `d`**: mapped, not wrapping around, the two writable ones
(frame and box) apart from every other, the frame, the box and the 32-byte constants 32-aligned,
the constants' bytes, the box's weight headers. -/
structure GeoOk [Kraken.Labels] (G : Geo) (d : DataMem) : Prop where
  regs : ∀ e ∈ slayAt G, Mapped d e.1 e.2 ∧ NoWrap e.1 e.2
  apart : ∀ i < 2, ∀ j, i ≠ j → ∀ a b, (slayAt G)[i]? = some a → (slayAt G)[j]? = some b →
    Apart a.1 a.2 b.1 b.2
  frAl : G.F.toNat % 32 = 0
  boxAl : G.box.toNat % 32 = 0
  consts : ∀ n ∈ lcpiNs, BytesAt d (addrOf (lcpi n)) (lcpiBytes n) ∧
    ((lcpiBytes n).length = 32 → (addrOf (lcpi n)).toNat % 32 = 0)
  hdr : ∀ c < 3, WordAt d (hdrAddr G.box c 1) 8 (G.wb c).toNat ∧ WordAt d (hdrAddr G.box c 2) 8 1600
  jt : ∀ t < 2, Mapped d (jtAddr t) 16 ∧ NoWrap (jtAddr t) 16 ∧ Apart G.F 6304 (jtAddr t) 16 ∧
    Apart G.box 30112 (jtAddr t) 16
  jtAt : JtAt d

end

public section

theorem rd_lt (d : DataMem) (a : BitVec 64) : (rd d a).toNat = wordOf d a 8 := by
  rw [rd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Runtime.LibcWitness.wordOf_lt d a)]

/-- A mapped word's bytes are its value's. -/
theorem byte_rd {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf (rd d a) i) := by
  rw [(show WordAt d a 8 (wordOf d a 8) from ⟨h, rfl⟩).byte hi, byteOf, rd_lt]
  congr 2
  rw [Nat.pow_mul]

/-- A word below `2^64` holds as its value's bytes. -/
theorem byte_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hv : v < 2 ^ 64)
    {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 v) i) := by
  rw [h.byte hi, byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.pow_mul]

/-- A sub-range of a mapped range. -/
theorem Mapped.sub {d : DataMem} {a : BitVec 64} {n o l : Nat} (h : Mapped d a n) (hl : o + l ≤ n) :
    Mapped d (a + BitVec.ofNat 64 o) l := fun i hi ↦ by
  rw [addr_add]; exact h _ (by omega)

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem Vread_frame {d : DataMem} {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} {i : Nat} (h : i < 788) :
    Vread d G pk i = rd d (G.F + BitVec.ofNat 64 (8 * i)) := by
  unfold Vread; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

omit [Kraken.Labels] in
theorem Vread_box {d : DataMem} {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} {j : Nat} (h : j < 3764) :
    Vread d G pk (788 + j) = rd d (G.box + BitVec.ofNat 64 (8 * j)) := by
  unfold Vread; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.add_sub_cancel_left]

omit [Kraken.Labels] in
theorem Vread_w {d : DataMem} {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} {c t : Nat} (hc : c < 3)
    (ht : t < 1600) : Vread d G pk (wVar c t) = rd d (G.wb c + BitVec.ofNat 64 (8 * t)) := by
  unfold Vread wVar
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    show (5000 + 1600 * c + t - 5000) / 1600 = c by omega, show (5000 + 1600 * c + t - 5000) % 1600 = t by omega]

omit [Kraken.Labels] in
theorem Vread_wb {d : DataMem} {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} {c : Nat} (hc : c < 3) :
    Vread d G pk (wbVar c) = G.wb c := by
  unfold Vread wbVar
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.add_sub_cancel_left]

omit [Kraken.Labels] in
theorem Vread_blk {d : DataMem} {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} :
    Vread d G pk blkVar = G.blk := by
  unfold Vread blkVar; simp

omit [Kraken.Labels] in
theorem Vread_pack {d : DataMem} {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} {x q s : Nat} (hx : x < 5)
    (hq : q < 32) (hs : s < 4) : Vread d G pk (packVar x q s) = pk x q s := by
  unfold Vread packVar
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show (20000 + 128 * x + 4 * q + s - 20000) / 128 = x by omega,
    show (20000 + 128 * x + 4 * q + s - 20000) % 128 / 4 = q by omega,
    show (20000 + 128 * x + 4 * q + s - 20000) % 4 = s by omega]

/-- The constants' words are their bytes. -/
def lcpiOk (n : Nat) : Bool :=
  (lcpiWords 0 n).all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ (lcpiBytes n).length) &&
    match w.v with
    | .lit x => (List.range w.n).all fun i ↦ byteOf (BitVec.ofNat 64 x) i == (lcpiBytes n).getD (w.off + i) 0
    | _ => false

omit [Kraken.Labels] in
theorem lcpiWords_r (idx n : Nat) : lcpiWords idx n = (lcpiWords 0 n).map fun w ↦ { w with r := idx } := by
  simp only [lcpiWords]
  split <;> simp

theorem slayAt_lcpi (G : Geo) (idx : Nat) :
    (slayAt G)[6 + idx]? = lcpiNs[idx]?.map fun n ↦ (addrOf (lcpi n), lcpiSize n) := by
  rw [slayAt, List.getElem?_append_right (by simp), List.getElem?_map]
  simp

omit [Kraken.Labels] in
theorem lcpiOk_all : ∀ n ∈ lcpiNs, lcpiOk n = true := by
  heavy_decide

/-- The staging's regions are `slayAt`. -/
theorem slay_at {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} {m : MachineData}
    (hrsp : reg m .rsp = G.F) (hr15 : reg m .r15 = G.box) :
    slay.at m (Vread m.dmem G pk) = slayAt G := by
  simp only [NativeRustcX64.reg] at hrsp hr15
  simp only [Layout.at, slay, slayAt, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, Base.addr, hrsp, hr15, Vread, wbVar, blkVar]
  rfl

/-- The staging reads and writes its frame and its box, and reads the weights, the block and the constants. -/
theorem slay_rgIn {Rd Wr : BitVec 64 → Prop} {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} {m : MachineData} (hrsp : reg m .rsp = G.F) (hr15 : reg m .r15 = G.box)
    (hC : ∀ p, InRange G.F 6304 p ∨ InRange G.box 30112 p → Rd p ∧ Wr p)
    (hR : ∀ p, (∃ c < 3, InRange (G.wb c) 12800 p) ∨ InRange G.blk 102400 p ∨ SkipConstFp p → Rd p) : RgIn Rd Wr slay (Vread m.dmem G pk) m := by
  have add := @ProverX64V3Clmul.Runtime.inRange_add
  intro r b n hr i hi
  rw [slay_at hrsp hr15] at hr
  by_cases h6 : 6 ≤ r
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h6
    rw [slayAt_lcpi] at hr
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have ht : t < 15 := (List.getElem?_eq_some_iff.mp hc).1
    have hcm : c ∈ lcpiNs := List.mem_of_getElem? hc
    have hs : ∀ c ∈ lcpiNs, lcpiSize c = (lcpiBytes c).length ∧ lcpiSize c < 2 ^ 64 := by decide
    refine ⟨hR _ (.inr (.inr (.inl ⟨c, hcm, ?_⟩))), fun h ↦ absurd ?_ h⟩
    · rw [← (hs c hcm).1]
      exact add (hs c hcm).2 hi
    · have : ∀ t < 15, 6 + t ∈ slay.ro := by decide
      exact this t ht
  · have h6 : r < 6 := by omega
    interval_cases r <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    · have := hC _ (.inl (add (by decide) hi))
      exact ⟨this.1, fun _ ↦ this.2⟩
    · have := hC _ (.inr (add (by decide) hi))
      exact ⟨this.1, fun _ ↦ this.2⟩
    · exact ⟨hR _ (.inl ⟨0, by decide, add (by decide) hi⟩), fun h ↦ absurd (by decide) h⟩
    · exact ⟨hR _ (.inl ⟨1, by decide, add (by decide) hi⟩), fun h ↦ absurd (by decide) h⟩
    · exact ⟨hR _ (.inl ⟨2, by decide, add (by decide) hi⟩), fun h ↦ absurd (by decide) h⟩
    · exact ⟨hR _ (.inr (.inl (add (by decide) hi))), fun h ↦ absurd (by decide) h⟩

/-- **A machine at a standard template**, read off: the regions where `G` says, the registers and
the frame's literal words hold. -/
theorem atCut_stdT {G : Geo} {pk : ℕ → ℕ → ℕ → BitVec 64} {m : MachineData}
    {regs : List (Reg64 × Sym)} {lits : List Write} (hG : GeoOk G m.dmem)
    (hrsp : reg m .rsp = G.F) (hr15 : reg m .r15 = G.box)
    (hregs : ∀ p ∈ regs, m.regs.get64 p.1 = p.2.eval (slay.env m (Vread m.dmem G pk)))
    (hlits : ∀ w ∈ frameLits lits, w.r = 0 ∧ ∀ i < w.n,
      m.dmem.get? (G.F + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (slay.env m (Vread m.dmem G pk))) i)) :
    AtCut slay (stdT regs lits) (Vread m.dmem G pk) m := by
  set V := Vread m.dmem G pk with hV
  set env := slay.env m V with henv
  have hat := slay_at (pk := pk) hrsp hr15
  have hregions : env.regions = slayAt G := hat
  have hbase : ∀ r, r < 21 → env.base r = ((slayAt G)[r]?.map (·.1)).getD 0 := fun r _ ↦ by
    simp only [Env.base, hregions]
  have hb0 : env.base 0 = G.F := hbase 0 (by decide)
  have hb1 : env.base 1 = G.box := hbase 1 (by decide)
  have hbw : ∀ c < 3, env.base (2 + c) = G.wb c := fun c hc ↦ by
    rw [hbase _ (by omega)]; interval_cases c <;> rfl
  have hmap : ∀ e ∈ slayAt G, Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2 := hG.regs
  have hfrM : Mapped m.dmem G.F 6304 := (hmap (G.F, 6304) (by simp [slayAt])).1
  have hboxM : Mapped m.dmem G.box 30112 := (hmap (G.box, 30112) (by simp [slayAt])).1
  have hwM : ∀ c < 3, Mapped m.dmem (G.wb c) 12800 := fun c hc ↦ by
    refine (hmap (G.wb c, 12800) ?_).1
    interval_cases c <;> simp [slayAt]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ?_ fun r r' b b' n n' hr hne h1 h2 ↦ ?_
    · rw [hregions]
      clear hregions hbase hb0 hb1 hbw hat
      generalize slayAt G = l at hmap
      induction l with
      | nil => trivial
      | cons e l ih => exact ⟨hmap e List.mem_cons_self, ih fun e' h ↦ hmap e' (List.mem_cons_of_mem _ h)⟩
    · rw [hregions] at h1 h2
      have hr21 : r < 21 := by
        have := (List.getElem?_eq_some_iff.mp h1).1; simpa [slayAt, lcpiNs] using this
      have hr2 : r < 2 := by
        by_contra hc
        apply hr
        show r ∈ [2, 3, 4, 5] ++ (List.range 15).map (· + 6)
        rcases (show r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ 6 ≤ r by omega) with h | h | h | h | h
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨r - 6, List.mem_range.mpr (by omega), by omega⟩)
      exact hG.apart r hr2 r' hne _ _ h1 h2
  refine AtCut.of hwf hregs (fun w hw i hi ↦ ?_) (fun p hp ↦ by simp [stdT] at hp) (fun q hq ↦ ?_)
  · simp only [stdT, List.mem_append] at hw
    rcases hw with ((hw | hw) | hw) | hw
    -- The frame.
    · simp only [frameWords, List.mem_mergeSort, List.mem_append, List.mem_filterMap,
        List.mem_range] at hw
      rcases hw with ⟨j, hj, hjw⟩ | hw
      · split at hjw
        · cases hjw
        · cases hjw
          simp only at hi ⊢
          rw [hb0, ← addr_add, byte_rd (Mapped.sub hfrM (by omega)) hi,
            show (Sym.var j).eval env = V j from rfl, hV, Vread_frame hj]
      · obtain ⟨hr, hb⟩ := hlits w hw
        rw [hr, hb0]
        exact hb i hi
    -- The box: its words, the weights' headers.
    · simp only [boxWords, List.mem_map, List.mem_range] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      have hi8 : i < 8 := by split_ifs at hi <;> exact hi
      clear hi
      -- A header's buffer word, its length word, a variable word.
      have hptr : ∀ j, 3752 ≤ j → j < 3761 → (j - 3752) % 3 = 1 →
          m.dmem.get? (G.box + BitVec.ofNat 64 (8 * j + i)) =
            some (byteOf ((Sym.ptr (2 + (j - 3752) / 3) 0).eval env) i) := fun j h1 h2 h3 ↦ by
        have hc : (j - 3752) / 3 < 3 := by omega
        rw [show 8 * j + i = (30016 + 24 * ((j - 3752) / 3) + 8 * 1) + i by omega, ← addr_add]
        have he : (Sym.ptr (2 + (j - 3752) / 3) 0).eval env = G.wb ((j - 3752) / 3) := by
          simp [Sym.eval, hbw _ hc]
        rw [he]
        have := byte_wordAt (hG.hdr _ hc).1 (G.wb _).isLt hi8
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      have hlen : ∀ j, 3752 ≤ j → j < 3761 → (j - 3752) % 3 = 2 →
          m.dmem.get? (G.box + BitVec.ofNat 64 (8 * j + i)) =
            some (byteOf ((Sym.lit 1600).eval env) i) := fun j h1 h2 h3 ↦ by
        have hc : (j - 3752) / 3 < 3 := by omega
        rw [show 8 * j + i = (30016 + 24 * ((j - 3752) / 3) + 8 * 2) + i by omega, ← addr_add]
        exact byte_wordAt (hG.hdr _ hc).2 (by decide) hi8
      have hvar : ∀ j < 3764, m.dmem.get? (G.box + BitVec.ofNat 64 (8 * j + i)) =
          some (byteOf ((Sym.var (788 + j)).eval env) i) := fun j hj ↦ by
        rw [← addr_add, byte_rd (Mapped.sub hboxM (by omega)) hi8,
          show (Sym.var (788 + j)).eval env = V (788 + j) from rfl, hV, Vread_box hj]
      split_ifs with h1 h2
      · exact hb1 ▸ hptr j h1.1 h1.2.1 h1.2.2
      · exact hb1 ▸ hlen j h2.1 h2.2.1 h2.2.2
      · exact hb1 ▸ hvar j hj
    -- The weights.
    · simp only [weightWords, List.mem_flatMap, List.mem_map, List.mem_range] at hw
      obtain ⟨c, hc, t, ht, rfl⟩ := hw
      simp only at hi ⊢
      rw [hbw c hc, ← addr_add, byte_rd (Mapped.sub (hwM c hc) (by omega)) hi]
      rw [show (Sym.var (wVar c t)).eval env = V (wVar c t) from rfl, hV, Vread_w hc ht]
    -- The constants.
    · simp only [constWords, List.mem_flatMap] at hw
      obtain ⟨⟨n, idx⟩, hp, hw⟩ := hw
      have hn := List.mem_zipIdx_iff_getElem?.mp hp
      have hnm : n ∈ lcpiNs := List.mem_of_getElem? hn
      rw [lcpiWords_r] at hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      have hok := List.all_eq_true.mp (lcpiOk_all n hnm) w0 hw0
      obtain ⟨x, hx⟩ : ∃ x, w0.v = .lit x := by
        revert hok; cases w0.v <;> simp
      simp only [hx, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at hok
      obtain ⟨⟨-, hle⟩, hby⟩ := hok
      simp only at hi ⊢
      have hR : env.regions[6 + idx]? = some (addrOf (lcpi n), lcpiSize n) := by
        rw [hregions, slayAt_lcpi, hn]; rfl
      rw [Env.base_eq hR, hx, show (Sym.lit x).eval env = BitVec.ofNat 64 x from rfl, hby i hi,
        (hG.consts n hnm).1 _ (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
  · simp only [slay, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, List.not_mem_nil,
      or_false] at hq
    rcases hq with (rfl | rfl) | ⟨n, ⟨hnm, h32⟩, rfl⟩
    · exact alignFact_ok (env := env) (b := G.F) (n := 6304) (by rw [hregions]; rfl) hG.frAl
    · exact alignFact_ok (env := env) (b := G.box) (n := 30112) (by rw [hregions]; rfl) hG.boxAl
    · have h1 : 1 ≤ n ∧ n < 16 := by simpa [lcpiNs] using hnm
      have hidx : lcpiNs[n - 1]? = some n := by
        rw [List.getElem?_eq_getElem (by simp [lcpiNs]; omega)]
        simp [lcpiNs, List.getElem_range']
        omega
      have hR : env.regions[5 + n]? = some (addrOf (lcpi n), lcpiSize n) := by
        rw [hregions, show 5 + n = 6 + (n - 1) by omega,
          slayAt_lcpi, hidx]; rfl
      exact alignFact_ok hR ((hG.consts n hnm).2 (of_decide_eq_true h32))

end


end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
