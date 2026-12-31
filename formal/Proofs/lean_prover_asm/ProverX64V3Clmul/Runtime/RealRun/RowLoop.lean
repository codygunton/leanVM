module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Pages
public import ProverX64V3Clmul.Runtime.RealRun.Rseq
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import ProverX64V3Clmul.Mle.MleEval.Rows

/-!
# `mle_eval`'s row loop on a record: `RowPre`, `DotAt`, `AtFold`

The checks of `Deployment.C1.Target.delayedSum` (`dot_step`, `row_end`): the loop's entry state `m1` is the first arrival at `mle_eval`'s directive 85 (`L21`, row `0`), the
state `st` is an arrival at directive 92 (`DotAt`) or 129 (`AtFold`) after it, on the same thread.

- `rowCtxOf s1`: `X : RowCtx` read from the registers at the entry: `buf = rax`, `tp = r12`, `wp = rsi - 160`, `P = r14`, `W8 = rdx / 64`, `R = r15 / r14`.
- `rowPreB` (`rowPre_of`): `RowPre X m1`. `dotAtB` (`dotAt_of`), `atFoldB` (`atFold_of`): `DotAt k X m1 h c st` and `AtFold k X m1 h st`, `h = rcx` and `c = r10 / 64` read from `st`.
- The model's `weightsAt`, `ksRow`, `rowVal` over the stop's memory are computed as `weightsAtS`, `ksRowS`, `rowValS` (`weightsAt_data`, …).
- `keptB` (`kept_of`): each region of the entry is still mapped. `rowBaseB` (`rowBase_of`): `RowBase`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters ProverX64V3Clmul.Mle.MleEval
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Pool.MleEvalPar.Eval (accN AccIn)

@[expose] public section

/-- The loop's fixed data, read from the registers at the entry of the loop. -/
def rowCtxOf (s : Stop) : RowCtx :=
  ⟨s.reg .rax, s.reg .r12, s.reg .rsi - 160#64, (s.reg .r15).toNat / (s.reg .r14).toNat, (s.reg .r14).toNat, (s.reg .rdx).toNat / 64⟩

/-- The 64-bit word in the 8 bytes from `a`, at the stop. -/
def word64S (s : Stop) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordVal s a 8)

/-- `weightsAt` of the stop's memory. -/
def weightsAtS (s : Stop) (wp : BitVec 64) (W8 : Nat) : List Weights8 :=
  (List.range W8).map fun c ↦
    ⟨fun q ↦ word64S s (wp + BitVec.ofNat 64 (192 * c + 8 * q.val)),
      fun q ↦ word64S s (wp + BitVec.ofNat 64 (192 * c + 64 + 8 * q.val)),
      fun q ↦ word64S s (wp + BitVec.ofNat 64 (192 * c + 128 + 8 * q.val))⟩

/-- `ksRow` of the stop's memory. -/
def ksRowS (s : Stop) (tp : BitVec 64) (P h W8 : Nat) : List (Fin 8 → BitVec 64) :=
  (List.range W8).map fun c q ↦ word64S s (tp + BitVec.ofNat 64 (8 * (h * P + 8 * c + q.val)))

/-- The three sums as a function, from their values. -/
def ofTri (t : BitVec 256 × BitVec 256 × BitVec 256) : Fin 3 → BitVec 256 := ![t.1, t.2.1, t.2.2]

/-- The three sums' values. -/
def tri (a : Fin 3 → BitVec 256) : BitVec 256 × BitVec 256 × BitVec 256 := (a 0, a 1, a 2)

/-- **The sums over the chunks `l`**, as `accN` and `dotBaseYmm` have them (`sums_eq`). These keep the sums as functions, and compiled code would compute all three sums of a chunk for each use of one,
so their time would be exponential in the number of the chunks. Here each step computes the three values. -/
def sums (l : List (Weights8 × (Fin 8 → BitVec 64))) : Fin 3 → BitVec 256 :=
  ofTri (l.foldl (fun t wk ↦ tri (dotHalf (ofTri (tri (dotHalf (ofTri t) wk.1 wk.2 0))) wk.1 wk.2 1)) (0#256, 0#256, 0#256))

/-- `rowVal` of the stop's memory. -/
def rowValS (s : Stop) (X : RowCtx) (h : Nat) : E :=
  (accUnreduced (sums ((weightsAtS s X.wp X.W8).zip (ksRowS s X.tp X.P h X.W8)))).reduce.toE

/-- The sums of the row `h` after `c` chunks. -/
def rowSums (s : Stop) (X : RowCtx) (h c : Nat) : Fin 3 → BitVec 256 := sums (((weightsAtS s X.wp X.W8).zip (ksRowS s X.tp X.P h X.W8)).take c)

/-- `EAt` of the element `e`. -/
def eAtEB (s : Stop) (a : BitVec 64) (e : E) : Bool :=
  wordAtB s a 8 (ProverAsm.Mle.F192.ofE e).c0.toNat && wordAtB s (a + 8#64) 8 (ProverAsm.Mle.F192.ofE e).c1.toNat && wordAtB s (a + 16#64) 8 (ProverAsm.Mle.F192.ofE e).c2.toNat

/-- `AccIn`. -/
def accInB (z : RegZmms) (acc : Fin 3 → BitVec 256) : Bool :=
  (List.range 4).all fun j ↦ decide (lane64 (z.get512 .mm3) j = lane64 (acc 0) j ∧ lane64 (z.get512 .mm2) j = lane64 (acc 1) j ∧
    lane64 (z.get512 .mm1) j = lane64 (acc 2) j)

/-- The regions `g` and `g'` do not overlap. -/
def disjRegion (g g' : Region) : Bool := decide (g.base + g.size ≤ g'.base) || decide (g'.base + g'.size ≤ g.base)

/-- The regions are pairwise disjoint. -/
def disjRegionsB (rs : List Region) : Bool := decide (List.Pairwise (fun g g' ↦ disjRegion g g' = true) rs)

/-- The region `g` is in the list, with the same base, size and, outside `R`, the same bytes. -/
def pairedB (R : List (BitVec 64 × Nat)) (g : Region) (rs : List Region) : Bool :=
  rs.any fun g' ↦ decide (g'.base = g.base) && decide (g'.size = g.size) &&
    sameRun (fun i ↦ inRegionsB R (g.base + i)) g g' 0 0 g.size

/-- **`sameOutsideB`, region by region**: the regions of each stop are pairwise disjoint, and each is paired with one of the other
with the same base and size and the same bytes outside `R`. It reads only the pages that differ (`sameOutsideB` looks each byte up in the lists). -/
def sameOutsideF (s0 s : Stop) (R : List (BitVec 64 × Nat)) : Bool :=
  fits s0.dataRegions && fits s.dataRegions && disjRegionsB s0.dataRegions && disjRegionsB s.dataRegions &&
    s0.dataRegions.all (pairedB R · s.dataRegions) && s.dataRegions.all (pairedB R · s0.dataRegions)

/-- `Kept`: each region of `s1` is mapped at `s`. -/
def keptB (s1 s : Stop) : Bool := fits s1.dataRegions && s1.dataRegions.all fun g ↦ mappedAtB s (BitVec.ofNat 64 g.base) g.size

/-- The rows already written are the model's. -/
def doneRowsB (s1 s : Stop) (X : RowCtx) (h : Nat) : Bool :=
  allBelow (fun x ↦ eAtEB s (X.buf + BitVec.ofNat 64 (24 * x)) (rowValS s1 X x)) h

/-- `RowBase X m1 d`: `s1` the loop's entry, `s` the state. -/
def rowBaseB (s1 s : Stop) (X : RowCtx) : Bool :=
  [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r13, .r14].all (fun r ↦ decide (s.reg r = s1.reg r)) &&
    decide (s.thread.zmms.get (AvxReg.xmm .mm0) = gSpill) && !s.df && keptB s1 s && sameOutsideF s1 s [(X.buf, 24 * X.R)]

/-- `RowPre X m1`, `X = rowCtxOf s1`. -/
def rowPreB (s1 : Stop) : Bool :=
  let X := rowCtxOf s1
  decide (s1.reg .rax = X.buf) && decide (s1.reg .rdx = BitVec.ofNat 64 (64 * X.W8)) && decide (s1.reg .rsi = X.wp + 160#64) &&
    decide (s1.reg .r8 = BitVec.ofNat 64 (8 * X.P)) && decide (s1.reg .r14 = BitVec.ofNat 64 X.P) && decide (X.P = 8 * X.W8) && decide (0 < X.W8) &&
    mappedAtB s1 X.buf (24 * X.R) && noWrapB X.buf (24 * X.R) && mappedAtB s1 X.wp (192 * X.W8) && noWrapB X.wp (192 * X.W8) &&
    mappedAtB s1 X.tp (8 * (X.R * X.P)) && noWrapB X.tp (8 * (X.R * X.P)) && apartB X.buf (24 * X.R) X.wp (192 * X.W8) &&
    apartB X.buf (24 * X.R) X.tp (8 * (X.R * X.P))

/-- `DotAt k X m1 h c st` at the arrival `s` at directive 92 of the function placed at `k`; `h = rcx`, `c = r10 / 64`. -/
def dotAtB [Host] (s1 s : Stop) (k : Nat) : Bool :=
  let X := rowCtxOf s1; let h := (s.reg .rcx).toNat; let c := (s.reg .r10).toNat / 64
  pcB s (k + 92) && rowBaseB s1 s X && decide (s.reg .rcx = BitVec.ofNat 64 h) &&
    decide (s.reg .r12 = X.tp + BitVec.ofNat 64 (8 * (h * X.P))) && decide (s.reg .r15 = BitVec.ofNat 64 ((X.R - h) * X.P)) &&
    decide (s.reg .r9 = X.wp + BitVec.ofNat 64 (192 * c + 160)) && decide (s.reg .r10 = BitVec.ofNat 64 (64 * c)) &&
    decide (h < X.R) && decide (c < X.W8) &&
    accInB s.thread.zmms (rowSums s1 X h c) && doneRowsB s1 s X h

/-- `AtFold k X m1 h st` at the arrival `s` at directive 129; `h = rcx`. -/
def atFoldB [Host] (s1 s : Stop) (k : Nat) : Bool :=
  let X := rowCtxOf s1; let h := (s.reg .rcx).toNat
  pcB s (k + 129) && rowBaseB s1 s X && decide (s.reg .rcx = BitVec.ofNat 64 h) &&
    decide (s.reg .r12 = X.tp + BitVec.ofNat 64 (8 * (h * X.P))) && decide (s.reg .r15 = BitVec.ofNat 64 ((X.R - h) * X.P)) &&
    decide (h < X.R) &&
    accInB s.thread.zmms (rowSums s1 X h X.W8) && doneRowsB s1 s X h

/-- For the text of a failure: the conjuncts of `dotAtB` (`atFold = false`) or `atFoldB` that are false. -/
def rowWhy [Host] (s1 s : Stop) (k : Nat) (dot : Bool) : String :=
  let X := rowCtxOf s1; let h := (s.reg .rcx).toNat; let c := if dot then (s.reg .r10).toNat / 64 else X.W8
  let ps : List (String × Bool) := [("pc", pcB s (k + (if dot then 92 else 129))), ("regs", [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r13, .r14].all (fun r ↦ decide (s.reg r = s1.reg r))),
    ("xmm0", decide (s.thread.zmms.get (AvxReg.xmm .mm0) = gSpill)), ("df", !s.df), ("kept", keptB s1 s), ("same", sameOutsideF s1 s [(X.buf, 24 * X.R)]),
    ("r12", decide (s.reg .r12 = X.tp + BitVec.ofNat 64 (8 * (h * X.P)))), ("r15", decide (s.reg .r15 = BitVec.ofNat 64 ((X.R - h) * X.P))),
    ("lt", decide (h < X.R)), ("acc", accInB s.thread.zmms (rowSums s1 X h c)), ("rows", doneRowsB s1 s X h)]
  s!"h {h}, c {c}, R {X.R}, P {X.P}, W8 {X.W8}; false: " ++ ", ".intercalate ((ps.filter (!·.2)).map (·.1))

end

public section

theorem word64S_data {s : Stop} (hf : fits s.dataRegions = true) (a : BitVec 64) : word64 s.data.dmem a = word64S s a := by
  unfold word64 word64S
  rw [wordOf_data hf]

theorem weightsAt_data {s : Stop} (hf : fits s.dataRegions = true) (wp : BitVec 64) (W8 : Nat) :
    ProverAsm.Runtime.weightsAt s.data.dmem wp W8 = weightsAtS s wp W8 := by
  simp only [ProverAsm.Runtime.weightsAt, weightsAtS, word64S_data hf]

theorem ksRow_data {s : Stop} (hf : fits s.dataRegions = true) (tp : BitVec 64) (P h W8 : Nat) :
    ksRow s.data.dmem tp P h W8 = ksRowS s tp P h W8 := by
  simp only [ksRow, ksRowS, word64S_data hf]

theorem ofTri_tri (a : Fin 3 → BitVec 256) : ofTri (tri a) = a := by
  funext i
  fin_cases i <;> rfl

theorem sums_eq (l : List (Weights8 × (Fin 8 → BitVec 64))) :
    sums l = l.foldl (fun acc wk ↦ dotHalf (dotHalf acc wk.1 wk.2 0) wk.1 wk.2 1) fun _ ↦ 0#256 := by
  have h : ∀ (l : List (Weights8 × (Fin 8 → BitVec 64))) (t : BitVec 256 × BitVec 256 × BitVec 256),
      ofTri (l.foldl (fun t wk ↦ tri (dotHalf (ofTri (tri (dotHalf (ofTri t) wk.1 wk.2 0))) wk.1 wk.2 1)) t) =
        l.foldl (fun acc wk ↦ dotHalf (dotHalf acc wk.1 wk.2 0) wk.1 wk.2 1) (ofTri t) := by
    intro l
    induction l with
    | nil => exact fun _ ↦ rfl
    | cons x l ih =>
      intro t
      rw [List.foldl_cons, List.foldl_cons, ih, ofTri_tri, ofTri_tri]
  have h0 : ofTri (0#256, 0#256, 0#256) = fun _ ↦ 0#256 := by
    funext i
    fin_cases i <;> rfl
  rw [sums, h, h0]

/-- `rowSums` is `accN` over the stop's memory. -/
theorem rowSums_eq (s : Stop) (X : RowCtx) (h c : Nat) : rowSums s X h c = accN (weightsAtS s X.wp X.W8) (ksRowS s X.tp X.P h X.W8) c := sums_eq _

theorem rowVal_data {s : Stop} (hf : fits s.dataRegions = true) (X : RowCtx) (h : Nat) :
    rowVal s.data.dmem X.wp X.tp X.P X.W8 h = rowValS s X h := by
  simp only [rowVal, rowValS, dotBaseYmm, sums_eq, weightsAt_data hf, ksRow_data hf]

theorem eAtE_of [Kraken.Labels] {s : Stop} {a : BitVec 64} {e : E} (h : eAtEB s a e = true) : EAt s.data.dmem a e := by
  simp only [eAtEB, Bool.and_eq_true] at h
  exact ⟨wordAt_of h.1.1, wordAt_of h.1.2, wordAt_of h.2⟩

theorem accIn_of {z : RegZmms} {acc : Fin 3 → BitVec 256} (h : accInB z acc = true) : AccIn z acc := by
  intro j hj
  have := (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  exact of_decide_eq_true this

theorem byteAt_some_has : ∀ {rs : List Region} {a : Nat}, (byteAt rs a).isSome → ∃ g ∈ rs, g.has a = true
  | [], a, h => by simp [byteAt] at h
  | g :: gs, a, h => by
    by_cases hg : g.has a = true
    · exact ⟨g, List.mem_cons_self .., hg⟩
    · simp only [byteAt, hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨g', hg', h'⟩ := byteAt_some_has h
      exact ⟨g', List.mem_cons_of_mem _ hg', h'⟩

theorem kept_of {s1 s : Stop} (h : keptB s1 s = true) : Kept s1.data.dmem s.data.dmem := by
  simp only [keptB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨f1, hall⟩ := h
  intro q hq
  rw [Stop.dmem_data, toMem_get? f1] at hq
  obtain ⟨g, hg, hhas⟩ := byteAt_some_has hq
  have hm := mappedAt_of (hall g hg)
  have hfg := of_decide_eq_true ((List.all_eq_true.mp f1) g hg)
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at hhas
  have := hm (q.toNat - g.base) (by omega)
  have e : BitVec.ofNat 64 g.base + BitVec.ofNat 64 (q.toNat - g.base) = q := by
    apply BitVec.eq_of_toNat_eq
    have := q.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := g.base) (by omega),
      Nat.mod_eq_of_lt (a := q.toNat - g.base) (by omega)]
    omega
  rw [e] at this
  exact this

theorem byteAt_of_disj {a : Nat} : ∀ {rs : List Region} {g : Region}, List.Pairwise (fun g g' ↦ disjRegion g g' = true) rs → g ∈ rs →
    g.has a = true → byteAt rs a = some (g.byte a)
  | [], _, _, hg, _ => by cases hg
  | g' :: gs, g, hp, hg, ha => by
    rw [byteAt]
    rcases List.mem_cons.mp hg with rfl | hg
    · simp [ha]
    · have hd := (List.pairwise_cons.mp hp).1 g hg
      have hpt := (List.pairwise_cons.mp hp).2
      split
      · rename_i h'
        exfalso
        simp only [disjRegion, Region.has, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd h' ha
        omega
      · exact byteAt_of_disj hpt hg ha

theorem sameOutside_f {s0 s : Stop} {R : List (BitVec 64 × Nat)} (h : sameOutsideF s0 s R = true) :
    SameOutside s0.data.dmem s.data.dmem (InRegions R) := by
  simp only [sameOutsideF, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨f0, f⟩, d0⟩, d⟩, p0⟩, p1⟩ := h
  have d0' := of_decide_eq_true d0
  have d' := of_decide_eq_true d
  intro p hp
  rw [Stop.dmem_data, Stop.dmem_data, toMem_get? f, toMem_get? f0]
  have hR : ∀ i, inRegionsB R (p.toNat - i + i) = false → False → False := fun _ _ h ↦ h
  -- the pairing, at `p`
  have pair : ∀ {rs rs' : List Region} {g : Region}, g ∈ rs → g.has p.toNat = true → pairedB R g rs' = true → ∃ g' ∈ rs', g'.has p.toNat = true ∧
      g'.byte p.toNat = g.byte p.toNat := by
    intro rs rs' g hg hhas hpair
    simp only [pairedB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpair
    obtain ⟨g', hg', ⟨hb, hs⟩, hall⟩ := hpair
    simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at hhas
    have := sameRun_of hall (show p.toNat - g.base < g.size by omega)
    rw [show g.base + (p.toNat - g.base) = p.toNat by omega, Nat.zero_add] at this
    refine ⟨g', hg', ?_, ?_⟩
    · simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · rcases this with he | hin
      · simp only [Region.byte, hb, he]
      · exfalso; apply hp
        simp only [inRegionsB, List.any_eq_true, decide_eq_true_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hin
        exact hin
  by_cases hex : ∃ g ∈ s0.dataRegions, g.has p.toNat = true
  · obtain ⟨g, hg, hhas⟩ := hex
    obtain ⟨g', hg', hh', hby⟩ := pair hg hhas (p0 g hg)
    rw [byteAt_of_disj d' hg' hh', byteAt_of_disj d0' hg hhas, hby]
  · simp only [not_exists, not_and, Bool.not_eq_true] at hex
    rw [byteAt_none hex]
    by_cases hex' : ∃ g ∈ s.dataRegions, g.has p.toNat = true
    · obtain ⟨g', hg', hhas'⟩ := hex'
      obtain ⟨g, hg, hh, -⟩ := pair hg' hhas' (p1 g' hg')
      exact absurd hh (by simp [hex g hg])
    · simp only [not_exists, not_and, Bool.not_eq_true] at hex'
      rw [byteAt_none hex']

theorem rowBase_of [Kraken.Labels] {s1 s : Stop} {X : RowCtx} (h : rowBaseB s1 s X = true) : RowBase X s1.data s.data := by
  simp only [rowBaseB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hr, hx⟩, hdf⟩, hk⟩, hs⟩ := h
  refine ⟨fun r hr' ↦ hr r hr', hx, by simpa [Stop.df_data] using hdf, kept_of hk, ?_⟩
  intro p hp
  exact sameOutside_f hs p fun ⟨r, hr', hin⟩ ↦ hp (by rw [List.mem_singleton.mp hr'] at hin; exact hin)

theorem rowPre_of [Kraken.Labels] {s1 : Stop} (h : rowPreB s1 = true) : RowPre (rowCtxOf s1) s1.data := by
  simp only [rowPreB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, mappedAt_of h8, noWrap_of h9, mappedAt_of h10, noWrap_of h11, mappedAt_of h12, noWrap_of h13,
    apart_of h14, apart_of h15⟩

theorem doneRowsOf [Kraken.Labels] {s1 s : Stop} {X : RowCtx} {h : Nat} (hf1 : fits s1.dataRegions = true) (hr : doneRowsB s1 s X h = true) :
    ∀ x < h, EAt s.data.dmem (X.buf + BitVec.ofNat 64 (24 * x)) (rowVal s1.data.dmem X.wp X.tp X.P X.W8 x) := by
  intro x hx
  rw [rowVal_data hf1]
  exact eAtE_of (allBelow_iff.mp hr x hx)

theorem dotAt_of [Host] {s1 s : Stop} {k : Nat} (hf1 : fits s1.dataRegions = true) (h : dotAtB s1 s k = true) :
    DotAt k (rowCtxOf s1) s1.data ((s.reg .rcx).toNat) ((s.reg .r10).toNat / 64) s.state := by
  simp only [dotAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, hb⟩, hrcx⟩, hr12⟩, hr15⟩, hr9⟩, hr10⟩, hlt⟩, hclt⟩, hacc⟩, hrows⟩ := h
  refine ⟨of_decide_eq_true hpc, rowBase_of hb, hrcx, hr12, hr15, hr9, hr10, hlt, hclt, ?_, doneRowsOf hf1 hrows⟩
  have := accIn_of hacc
  rw [rowSums_eq] at this
  rw [weightsAt_data hf1, ksRow_data hf1]
  exact this

theorem atFold_of [Host] {s1 s : Stop} {k : Nat} (hf1 : fits s1.dataRegions = true) (h : atFoldB s1 s k = true) :
    AtFold k (rowCtxOf s1) s1.data ((s.reg .rcx).toNat) s.state := by
  simp only [atFoldB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hpc, hb⟩, hrcx⟩, hr12⟩, hr15⟩, hlt⟩, hacc⟩, hrows⟩ := h
  refine ⟨of_decide_eq_true hpc, rowBase_of hb, hrcx, hr12, hr15, hlt, ?_, doneRowsOf hf1 hrows⟩
  have := accIn_of hacc
  rw [rowSums_eq] at this
  rw [weightsAt_data hf1, ksRow_data hf1]
  exact this

end

end ProverX64V3Clmul.Runtime.RealRun
