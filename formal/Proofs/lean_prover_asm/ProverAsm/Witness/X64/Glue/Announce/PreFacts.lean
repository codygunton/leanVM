module

public import ProverAsm.Witness.X64.Glue.Announce.Start
public import ProverAsm.Witness.X64.Glue.Announce.PreLane

/-!
# The prefix's facts: the placements and the edges

`committed_size` as a sum over the placements (`psum`, `placedWords_eq`); the placements' words at a cut of the
prefix (`pl_word`) and their lanes (`lane_at`); the facts `PS` at a leaf (`PS_leaf`); and the prefix's edges, into
a loop's head with its placements' region 6 (`Ok.pedge6`) or into the chain's start `c0` (`Ok.pedge0`).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement (TablesAt tableRegions tableAlign)
open LeanVM.Protocol.KeccakHash (wordBytes)
open ProverAsm.Transcript.X64Tier (inRange_add Disjoint.head_apart Disjoint.append_apart Apart.symm Apart.sub
  not_inRange_of_apart load_of_wordAt)

@[expose] public section

/-! ## `committed_size` -/

/-- A placement's share of `committed_size`: `2 ^ (variables % 64)`, or `0` for none. -/
def pc : Option Nat → Nat
  | some v => 2 ^ (v % 64)
  | none => 0

/-- Placement `i`'s share. -/
def pci (pl : List (Option Nat)) (i : Nat) : Nat := pc (pl.getD i none)

/-- The first `j` placements' shares. -/
def psum (pl : List (Option Nat)) (j : Nat) : Nat := ((pl.take j).map pc).sum

theorem psum_succ (pl : List (Option Nat)) {j : Nat} (hj : j < pl.length) :
    psum pl (j + 1) = psum pl j + pci pl j := by
  unfold psum pci
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.map_append, List.sum_append, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]
  simp

theorem psum_add (pl : List (Option Nat)) {j : Nat} : ∀ {m : Nat}, j + m ≤ pl.length →
    psum pl (j + m) = psum pl j + ((List.range m).map fun i ↦ pci pl (j + i)).sum
  | 0, _ => by simp
  | m + 1, h => by
    rw [← Nat.add_assoc, psum_succ pl (by omega), psum_add pl (m := m) (by omega), List.range_succ, List.map_append,
      List.sum_append]
    simp [Nat.add_assoc]

theorem placedWords_eq (pl : List (Option Nat)) : placedWords pl = psum pl pl.length % 2 ^ 64 := by
  unfold placedWords psum
  rw [List.take_length]
  congr 1
  induction pl with
  | nil => rfl
  | cons o l ih => cases o <;> simp_all [pc]

theorem sumB_ofNat (l : List Nat) : sumB (l.map (BitVec.ofNat 64)) = BitVec.ofNat 64 l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumB, List.map_cons, List.foldr_cons, List.sum_cons] at ih ⊢; rw [ih, BitVec.ofNat_add]

theorem sumB_map_add {α : Type} (l : List α) (f h : α → BitVec 64) :
    sumB (l.map fun i ↦ f i + h i) = sumB (l.map f) + sumB (l.map h) := by
  induction l with
  | nil => simp [sumB]
  | cons a l ih =>
    simp only [sumB, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    ac_rfl

/-! ## The placements -/

theorem wordAt_lt8 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_append, List.sum_append]
  have h : ∀ j, ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat < 256 := fun j ↦ UInt8.toNat_lt _
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7
  simp only [Nat.reducePow] at *
  omega

section
variable [Kraken.Labels] {x : Ctx}

/-- The placements' address. -/
abbrev Ctx.B (x : Ctx) : BitVec 64 := BitVec.ofNat 64 (x.fw0 1976)

theorem Ok.plen (hx : Ok x) : x.fw0 1984 = x.pl.length := hx.pre.2.2.2.2.2.2.2.2.2.2.1

theorem Ok.plAt (hx : Ok x) : PlacementsAt x.m0.dmem x.B x.pl := hx.pre.2.2.2.2.2.2.2.2.2.2.2.1

theorem Ok.pl_mem (hx : Ok x) : (x.B, 24 * x.pl.length) ∈ proveAnnounceLoc.reads x.m0 := by
  rw [← hx.plen]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Ok.pl_nw (hx : Ok x) : x.B.toNat + 24 * x.pl.length ≤ 2 ^ 64 := (hx.readsMapped _ hx.pl_mem).2

/-- The placements apart from the public input and the IV. -/
theorem Ok.pl_apart (hx : Ok x) : Apart (BitVec.ofNat 64 (x.fw0 472)) 48 x.B (24 * x.pl.length) ∧
    Apart (reg x.m0 .rbp + 184#64) 32 x.B (24 * x.pl.length) := by
  have h := hx.disj.2
  rw [← hx.plen]
  simp only [AnnounceLoc.reads, proveAnnounceLoc, List.cons_append, List.pairwise_cons] at h
  exact ⟨h.2.2.1 _ List.mem_cons_self, h.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The placements apart from the stack and the frame. -/
theorem Ok.pl_big (hx : Ok x) : Apart (x.r0 - BitVec.ofNat 64 x.S) (x.S + 2888) x.B (24 * x.pl.length) :=
  Disjoint.head_apart hx.disj _ (List.mem_append_left _ hx.pl_mem)

end

section
variable [Host] {k : Nat} {x : Ctx}

theorem Ok.lab_align (hx : Ok x) : (Kraken.label! ".LCPI325_2").toBitVec.toNat % 16 = 0 := by
  have h := (hx.tables _ (show (".LCPI325_2", wordBytes 0x600000000 ++ wordBytes 4) ∈ announceTables by
    simp [announceTables])).2.2
  have h16 : tableAlign ".LCPI325_2" = 16 := by decide
  dsimp only at h
  rwa [h16] at h

/-- **A far byte at a cut** whose dirty ranges are in the frame is as at the entry. -/
theorem far_cut (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 2896) {a : BitVec 64} (ha : Far x a) :
    st.data.dmem.get? a = x.m0.dmem.get? a :=
  hA.frame a fun h ↦ by
    rcases h with h | h | h | h
    · refine inLim_far hx hA hrs (fun q hq ↦ ⟨.inl (hd q hq).1, ?_⟩) h ha
      rw [(hd q hq).1]
      simp only [sizeAt, hrs, Option.map_some, Option.getD_some]
      exact (hd q hq).2
    · exact h
    · exact hx.out_far h ha
    · exact unm_far h ha

/-- **The placements' words at a cut** of the prefix: placement `i`'s tag, and its `variables` if it has one. -/
theorem pl_word (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 2896) {i : Nat} (hi : i < x.pl.length) :
    WordAt st.data.dmem (x.B + BitVec.ofNat 64 (24 * i)) 8 (if x.pl[i].isSome then 1 else 0) ∧
      ∀ v, x.pl[i] = some v → WordAt st.data.dmem (x.B + BitVec.ofNat 64 (24 * i + 8)) 8 v := by
  obtain ⟨h1, h2⟩ := hx.plAt i hi
  have hag : ∀ o, o + 8 ≤ 24 → ∀ t < 8, st.data.dmem.get? (x.B + BitVec.ofNat 64 (24 * i + o) + BitVec.ofNat 64 t) =
      x.m0.dmem.get? (x.B + BitVec.ofNat 64 (24 * i + o) + BitVec.ofNat 64 t) := fun o ho t ht ↦ by
    rw [addr_add]
    exact far_cut hx hA hrs hd (hx.read_far hx.pl_mem (i := 24 * i + o + t) (by simp only; omega))
  refine ⟨h1.of_agree fun t ht ↦ ?_, fun v hv ↦ (h2 v hv).of_agree fun t ht ↦ hag 8 (by omega) t ht⟩
  have := hag 0 (by omega) t ht
  rwa [Nat.add_zero] at this

/-- **A placement's lane at a cut** whose region 6 is the placements from `j` on. -/
theorem lane_at (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 2896) {gh sz : Nat} (h6 : A.rs[6]? = some (gh, sz)) {j i : Nat}
    (hb : g gh = x.B + BitVec.ofNat 64 (24 * j)) (hji : j + i < x.pl.length) :
    (laneS (24 * i)).eval (A.envAt k g st.data) = BitVec.ofNat 64 (pci x.pl (j + i)) := by
  have hbase : (A.envAt k g st.data).base 6 = x.B + BitVec.ofNat 64 (24 * j) := by
    rw [Env.base_eq (b := g gh) (n := sz) (by show (A.regions g)[6]? = _; rw [Cut.regions_get, h6]; rfl), hb]
  have e : ∀ o, (A.envAt k g st.data).base 6 + BitVec.ofNat 64 (24 * i + o) =
      x.B + BitVec.ofNat 64 (24 * (j + i) + o) := fun o ↦ by
    rw [hbase, addr_add, show 24 * j + (24 * i + o) = 24 * (j + i) + o by omega]
  obtain ⟨w1, w2⟩ := pl_word hx hA hrs hd hji
  have hT : (A.envAt k g st.data).load 6 (24 * i) 8 =
      BitVec.ofNat 64 (if x.pl[j + i].isSome then 1 else 0) := by
    apply load_of_wordAt
    show WordAt st.data.dmem _ 8 _
    have := e 0
    rw [Nat.add_zero, Nat.add_zero] at this
    rw [this]
    exact w1
  have hpci : pci x.pl (j + i) = pc x.pl[j + i] := by
    simp [pci, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hji]
  rw [hpci]
  rcases h : x.pl[j + i] with _ | v
  · rw [h] at hT
    rw [laneS_eval _ (c := false) (v := 0) hT (fun h ↦ absurd h Bool.false_ne_true) (by decide)]
    rfl
  · rw [h] at hT
    have hw := w2 v h
    have hv : v < 2 ^ 64 := wordAt_lt8 hw
    rw [laneS_eval _ (c := true) (v := v) hT (fun _ ↦ by
      apply load_of_wordAt
      show WordAt st.data.dmem _ 8 _
      rw [e 8]
      exact hw) hv]
    rfl

/-! ## The facts at a leaf -/

/-- The bytes of the range `(0, 200, 232)` at a cut whose region 0 is the frame are the frame's. -/
theorem limP_near (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8)) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) limP a) : Near x a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [limP, List.mem_singleton] at hq
  subst hq
  dsimp only at h1 h2
  rw [region0 hA hrs st.data, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := fragBase x.m0) (n := 2896) (a := a) (by omega) (by omega)
  exact hx.frag_near (inRange_add _ hi)

/-- **The start's facts at a leaf**, the ghosts below 57 (but 51) kept. -/
theorem PS_leaf (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hP : PS x g st.data) {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d)
    (hwi : writesWithin S limP = true) {g' : Nat → BitVec 64} (hg : ∀ i, i < 57 → i ≠ 51 → g' i = g i) :
    PS x g' d := by
  obtain ⟨hdf, hsc, hpi, hiv, h18, h19, h52, h53, ⟨h54, h55, h56⟩, hrt⟩ := hP
  refine ⟨hm.df.trans hdf, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩,
    hrt.keep hx (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hwi) fun a h ↦ .inl (limP_near hx hA hrs h)⟩
  · rw [hg _ (by omega) (by omega)]; exact hsc i hi
  · rw [hg _ (by omega) (by omega)]; exact hpi i hi
  · rw [hg _ (by omega) (by omega)]; exact hiv i hi
  · rw [hg _ (by omega) (by omega)]; exact h18
  · rw [hg _ (by omega) (by omega)]; exact h19
  · rw [hg _ (by omega) (by omega)]; exact h52
  · rw [hg _ (by omega) (by omega)]; exact h53
  · rw [hg _ (by omega) (by omega)]; exact h54
  · rw [hg _ (by omega) (by omega)]; exact h55
  · rw [hg _ (by omega) (by omega)]; exact h56

/-! ## The edges -/

/-- The frame's range `(0, 200, 232)` at `A` is the same range at `B`, both with region 0 the frame and its ghost
kept. -/
theorem cov_frame {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hA : A.rs[0]? = some (17, 2888 + 8)) (hB : B.rs[0]? = some (17, 2888 + 8)) (h17 : g' 17 = g 17)
    {a : BitVec 64} (h : InLim (A.envAt k g d) limP a) : InLim (B.envAt k g' d') limP a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  refine ⟨q, hq, b, sz, ?_, h1, h2⟩
  simp only [limP, List.mem_singleton] at hq
  subst hq
  have hb' : (A.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, hA] at hb'
  show (B.regions g')[0]? = _
  rw [Cut.regions_get, hB, ← hb']
  simp [h17]

/-- The `Program` alias at `B`: RBP `184` bytes before the IV (region 2), both ghosts kept. -/
theorem rbp_alias {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st : MachineState} {d : MachineData} (hA : At2 k x.m0 8 x.Out no A P g st) (h19 : g 19 = reg x.m0 .rbp + 184#64)
    (hB2 : B.rs[2]? = some (19, 32)) (h7 : g' Reg64.rbp.idx = g Reg64.rbp.idx) (h19' : g' 19 = g 19) :
    (Sym.var Reg64.rbp.idx).eval (B.envAt k g' d) = (B.envAt k g' d).base 2 + BitVec.ofInt 64 (-184) := by
  rw [Env.base_eq (b := g' 19) (n := 32) (by show (B.regions g')[2]? = _; rw [Cut.regions_get, hB2]; rfl)]
  show g' Reg64.rbp.idx = _
  rw [h7, h19', h19, hA.fixed.regs .rbp, BitVec.add_assoc, show 184#64 + BitVec.ofInt 64 (-184) = 0#64 from rfl,
    BitVec.add_zero]

/-- `.LCPI325_2` 16-aligned at `B`'s region 3. -/
theorem align3 (hx : Ok x) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} (hB3 : B.rs[3]? = some (54, 16))
    (h54 : g' 54 = (Kraken.Labels.label! ".LCPI325_2").toBitVec) :
    ((alignFact 3 16).1.eval (B.envAt k g' d)).toNat < (alignFact 3 16).2 := by
  have hb : (B.envAt k g' d).base 3 = (Kraken.label! ".LCPI325_2").toBitVec := by
    rw [Env.base_eq (b := g' 54) (n := 16) (by show (B.regions g')[3]? = _; rw [Cut.regions_get, hB3]; rfl), h54]
  have hal := hx.lab_align
  simp only [alignFact, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [hb, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [Host] in
/-- The prefix's cuts' regions below 6: the frame, the public input, the IV, the constants. -/
theorem prefix_regions {A : Cut2} {q : List (Nat × Nat)} (h : A.rs = rs0 ++ labRs ++ q) {g : Nat → BitVec 64}
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) (hr : r < 6) :
    (r = 0 ∧ b = g 17 ∧ n = 2896) ∨ (r = 1 ∧ b = g 18 ∧ n = 48) ∨ (r = 2 ∧ b = g 19 ∧ n = 32) ∨ 3 ≤ r := by
  rw [Cut.regions_get, h] at hb
  obtain _ | _ | _ | r := r
  · simp [rs0] at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
  · simp [rs0] at hb; exact .inr (.inl ⟨rfl, hb.1.symm, hb.2.symm⟩)
  · simp [rs0] at hb; exact .inr (.inr (.inl ⟨rfl, hb.1.symm, hb.2.symm⟩))
  · exact .inr (.inr (.inr (by omega)))

/-- **An edge into a loop's head** `B`, its region 6 the placements `24 j` bytes on. -/
theorem Ok.pedge6 (hx : Ok x) {A B : Cut2} {Pa Pb : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 8 x.Out no A Pa g st) (hPS : PS x g st.data)
    {qa : List (Nat × Nat)} (hArs : A.rs = rs0 ++ labRs ++ qa) (hAd : ∀ q ∈ A.dirty, q = (0, 200, 232))
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} (hok : edgeOkF 18 σ A B 6 S limP = true)
    (hwi : writesWithin S limP = true) {gh sz j : Nat} (hsz : 0 < sz) (hBrs : B.rs = rs0 ++ labRs ++ [(gh, sz)])
    (hBro : B.ro = [3, 4, 5, 6]) (hBborn : B.born = []) (hBal : B.aliases = [(.var Reg64.rbp.idx, 2, -184)])
    (hBbd : B.bounds = [alignFact 3 16]) (hBd : B.dirty = limP)
    (hg : ∀ i, i < 57 → i ≠ 51 → gOf σ (A.envAt k g st.data) i = g i)
    (hb6 : gOf σ (A.envAt k g st.data) gh = x.B + BitVec.ofNat 64 (24 * j)) (hj : 24 * j + sz ≤ 24 * x.pl.length)
    (hP : Pb (gOf σ (A.envAt k g st.data)) st1.data) :
    At2 k x.m0 8 x.Out no B Pb (gOf σ (A.envAt k g st.data)) st1 := by
  obtain ⟨-, -, -, -, h18, h19, -, -, ⟨h54, -, -⟩, -⟩ := hPS
  have hrs0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hArs]; rfl
  have hB0 : B.rs[0]? = some (17, 2888 + 8) := by rw [hBrs]; rfl
  have hd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 2896 := fun q hq ↦ by rw [hAd q hq]; decide
  have hnw := hx.pl_nw
  have hBj : (x.B + BitVec.ofNat 64 (24 * j)).toNat = x.B.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  -- a byte of the new region is far
  have hfar : ∀ i < sz, Far x (x.B + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact hx.read_far hx.pl_mem (by simp only; omega)
  have hg17 := hg 17 (by omega) (by omega)
  refine hA.nextF hm hpc hok (fun r hr b n hb ↦ ?_) ?_ ?_ ?_ hP
  · -- region 6, the placements
    have hr6 : r = 6 := by have := regions_lt hb; rw [hBrs] at this; simp [rs0, labRs] at this; omega
    subst hr6
    rw [Cut.regions_get, hBrs] at hb
    simp [rs0, labRs] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hb6]
    refine ⟨fun i hi ↦ ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne hr2 hro ↦ ?_,
      fun _ i hi hO ↦ hx.out_far hO (hfar i hi), fun h ↦ by rw [hBborn] at h; cases h⟩
    · have hl := far_keep hx hA hrs0 (fun q hq ↦ ⟨.inl (hd q hq).1, by
        rw [(hd q hq).1]; simp only [sizeAt, hrs0, Option.map_some, Option.getD_some]; exact (hd q hq).2⟩) hm hwi
        (fun q hq ↦ by simp only [limP, List.mem_singleton] at hq; subst hq; refine .inl ⟨.inl rfl, ?_⟩
                       simp only [sizeAt, hrs0, Option.map_some, Option.getD_some]; decide) (hfar i hi)
      rw [hl]
      exact (hfar i hi).2.2
    · have hr2' : r2 < 6 ∨ 6 < r2 := by omega
      rcases hr2' with hr2' | hr2'
      · rcases prefix_regions hBrs hr2 hr2' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h3
        · rw [hg17, base17 hA]
          have hbig := hx.pl_big
          have hbt := hx.big_toNat
          have h0 := hx.r0
          have hS8 := hx.S8
          have hfb : (fragBase x.m0).toNat = x.r0.toNat - 8 := fragBase_toNat (by simp only [Ctx.r0] at *; omega)
          exact Apart.symm (Apart.sub (Apart.symm (Apart.sub (Apart.symm hbig) (by rw [hBj]; omega)
            (by rw [hBj]; omega))) (by rw [hbt, hfb]; omega) (by rw [hbt, hfb]; omega))
        · rw [hg 18 (by omega) (by omega), h18]
          exact Apart.sub (Apart.symm hx.pl_apart.1) (by rw [hBj]; omega) (by rw [hBj]; omega)
        · rw [hg 19 (by omega) (by omega), h19]
          exact Apart.sub (Apart.symm hx.pl_apart.2) (by rw [hBj]; omega) (by rw [hBj]; omega)
        · rw [hBro] at hro
          simp at hro
          omega
      · have := regions_lt hr2; rw [hBrs] at this; simp [rs0, labRs] at this; omega
  · intro q hq
    rw [hBal, List.mem_singleton] at hq
    subst hq
    exact rbp_alias hA h19 (by rw [hBrs]; rfl) (hg _ (by decide) (by decide)) (hg 19 (by omega) (by omega))
  · intro q hq
    rw [hBbd, List.mem_singleton] at hq
    subst hq
    exact align3 hx (by rw [hBrs]; rfl) (by rw [hg 54 (by omega) (by omega)]; exact h54)
  · rintro a (h | h)
    · refine .inl ?_
      rw [hBd]
      rcases inLim_append.mp h with h | h
      · obtain ⟨q, hq, h'⟩ := h
        exact cov_frame hrs0 hB0 hg17 ⟨q, by rw [hAd q hq]; simp [limP], h'⟩
      · exact cov_frame hrs0 hB0 hg17 h
    · exact h.elim

/-- **An edge into the chain's start** `c0`. -/
theorem pedge0 {A : Cut2} {Pa Pb : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 8 x.Out no A Pa g st) (hPS : PS x g st.data)
    {qa : List (Nat × Nat)} (hArs : A.rs = rs0 ++ labRs ++ qa) (hAd : ∀ q ∈ A.dirty, q = (0, 200, 232))
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + c0.i)) {σ : List (Nat × Sym)} (hok : edgeOkF 18 σ A c0 3 S limP = true)
    (hg : ∀ i, i < 57 → i ≠ 51 → gOf σ (A.envAt k g st.data) i = g i)
    (hP : Pb (gOf σ (A.envAt k g st.data)) st1.data) :
    At2 k x.m0 8 x.Out no c0 Pb (gOf σ (A.envAt k g st.data)) st1 := by
  obtain ⟨-, -, -, -, -, h19, -, -, -, -⟩ := hPS
  have hrs0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hArs]; rfl
  refine hA.nextF hm hpc hok (fresh2_none (by decide)) ?_ (fun q hq ↦ by cases hq) ?_ hP
  · intro q hq
    simp only [c0, List.mem_singleton] at hq
    subst hq
    exact rbp_alias hA h19 rfl (hg _ (by decide) (by decide)) (hg 19 (by omega) (by omega))
  · rintro a (h | h)
    · refine .inl ?_
      rcases inLim_append.mp h with h | h
      · obtain ⟨q, hq, h'⟩ := h
        exact cov_frame (B := c0) hrs0 rfl (hg 17 (by omega) (by omega))
          ⟨q, by rw [hAd q hq]; simp [limP], h'⟩
      · exact cov_frame (B := c0) hrs0 rfl (hg 17 (by omega) (by omega)) h
    · exact h.elim

end

end

end ProverAsm.Witness.X64.Glue.Announce
