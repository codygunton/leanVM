module

public import ProverAsm.Runtime.X64.LinkedCover
public import ProverAsm.Runtime.X64.LinkedNames
import ProverAsm.Heavy

/-!
# The linked-file premises from one check on the sections of a layout

`linkedOk secs I J` is a `Bool` on the sections `secs` of a layout, for the image `I` and the further read-only objects
`J`. With `structuralOkExt` it gives, on the host of the layout:

- `linkedFacts_of_ok`: `LinkedFacts I J`, the facts on linked addresses that the run of Prove takes;
- `layoutSecs_of_ok`: the body of `LayoutSecs`.

The check reads the sections once into lists of numbers: the address of each label (`labelTab`), the sections that begin
with a label (`headTab`), and the bytes of the sections of a kind (`pickTab`). The read-only objects are in the sections
that no static, GOT slot or `tls_index` begins, so they may share bytes with each other. The `tls_index`es are in the
sections that one of them begins, so all may be at one address.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Bus.X64.LayoutTables (inPrefixLabel)
open ProverAsm.Statement.Bus (keccakHeadLabel)

@[expose] public section

/-! ## The lists of numbers -/

/-- The labels of a data section and their addresses, from the address `a`: each label's number and its address. It ends
at an instruction, so a function gives its first labels only. -/
def labelsFrom : Program → List Nat → Nat → List (Nat × Nat)
  | .instr _ :: _, _ :: _, _ => []
  | .label l :: ds, _ :: ns, a => (labelKey l, a) :: labelsFrom ds ns a
  | d :: ds, n :: ns, a => labelsFrom ds ns (a + directiveBytes d n)
  | _, _, _ => []

/-- The addresses of the labels of the sections. -/
def labelTab (secs : List (FlatSec Instr ConstExpr)) : List (Nat × Nat) :=
  secs.flatMap fun s ↦ labelsFrom s.prog s.dirSizes s.vaddr

/-- The number of the label that begins the section. -/
def headKey (s : FlatSec Instr ConstExpr) : Option Nat :=
  match s.prog with
  | .label l :: _ => some (labelKey l)
  | _ => none

/-- Each label that begins a section, with the section's bytes. -/
def headTab (secs : List (FlatSec Instr ConstExpr)) : List (Nat × Nat) :=
  secs.filterMap fun s ↦ (headKey s).map (·, s.byteLen)

/-- A label of `ks` begins the section. -/
def startsIn (ks : List Nat) (s : FlatSec Instr ConstExpr) : Bool :=
  match headKey s with
  | some k => ks.any (Nat.beq k)
  | none => false

/-- The labels of `I` that are no read-only object, and the runtime's GOT slots. -/
def otherRg (I : Image) : List Rg := tlsRg I ++ ownRg I

/-- The start and the end of each section of the kind `p`. -/
def pickTab (p : FlatSec Instr ConstExpr → Bool) (secs : List (FlatSec Instr ConstExpr)) : List (Nat × Nat) :=
  secs.filterMap fun s ↦ bif p s then some (s.vaddr, s.vaddr + s.byteLen) else none

/-- The address of `l`. -/
def addrIn (tab : List (Nat × Nat)) (l : Label) : Option Nat := (tab.find? fun e ↦ Nat.beq (labelKey l) e.1).map (·.2)

/-- The bytes from `lo` to `hi` are in the intervals `free`, in at most `f` steps from one interval to the next. -/
def covered (free : List (Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, lo, hi => Nat.ble hi lo
  | f + 1, lo, hi => Nat.ble hi lo ||
    match free.find? fun e ↦ Nat.ble e.1 lo && Nat.blt lo e.2 with
    | some e => covered free f e.2 hi
    | none => false

/-! ## The checks -/

/-- `r` is a read-only object in the sections `free`. -/
def coverOk (tab free : List (Nat × Nat)) (r : Rg) : Bool :=
  match addrIn tab r.1 with
  | some a => Nat.blt 0 r.2.2 && covered free r.2.2 (a + r.2.1) (a + r.2.1 + r.2.2)
  | none => false

/-- `r` has a section of its own. -/
def spanOk (heads : List (Nat × Nat)) (r : Rg) : Bool :=
  heads.any fun e ↦ Nat.beq (labelKey r.1) e.1 && Nat.ble (r.2.1 + r.2.2) e.2

/-- The label has a multiple of `a.2` as its address. -/
def alignOk (tab : List (Nat × Nat)) (a : Label × Nat) : Bool :=
  match addrIn tab a.1 with
  | some v => Nat.blt v (2 ^ 64) && Nat.beq (v % a.2) 0
  | none => false

/-- The label is not at `0`. -/
def posOk (tab : List (Nat × Nat)) (l : Label) : Bool :=
  match addrIn tab l with
  | some a => Nat.blt 0 a && Nat.blt a (2 ^ 64)
  | none => false

/-- The object of `p.2` bytes ends below `2 ^ 64`. -/
def endOk (tab : List (Nat × Nat)) (p : Label × Nat) : Bool :=
  match addrIn tab p.1 with
  | some a => Nat.blt (a + p.2) (2 ^ 64)
  | none => false

/-- The two objects are apart. -/
def apartOk (tab : List (Nat × Nat)) (p p' : Label × Nat) : Bool :=
  match addrIn tab p.1, addrIn tab p'.1 with
  | some a, some b => Nat.blt a (2 ^ 64) && Nat.blt b (2 ^ 64) && (Nat.ble (a + p.2) b || Nat.ble (b + p'.2) a)
  | _, _ => false

/-- A section of at least `p.2` bytes starts at the label. -/
def secOk (tab : List (Nat × Nat)) (secs : List (FlatSec Instr ConstExpr)) (p : Label × Nat) : Bool :=
  match addrIn tab p.1 with
  | some a => Nat.blt a (2 ^ 64) && secs.any fun s ↦ Nat.beq s.vaddr a && Nat.ble p.2 s.byteLen
  | none => false

instance (A : Label → Nat) (g : List (Label × List UInt8) × List (Label × Nat)) : Decidable (GroupNum A g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The objects of the group are apart where their bytes differ. -/
def groupOk (tab : List (Nat × Nat)) (g : List (Label × List UInt8) × List (Label × Nat)) : Bool :=
  ((groupRg g).all fun r ↦ (addrIn tab r.1).isSome) && decide (GroupNum (fun l ↦ (addrIn tab l).getD 0) g)

/-- The tables that the build and its callees read (`EntryImage.buildTs`). -/
def buildTables' : List (Label × List UInt8) :=
  buildTables ++ blockLanesTables ++ runRodata ++ Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables

/-- The build's read-only objects, of which `BuildLink` speaks. -/
def buildNames : List (Label × Nat) :=
  buildVtables ++ [(Keccak.rcLabel, TranscriptTier.rcSize)] ++
    (buildTables'.map (fun t ↦ (t.1, t.2.length)) ++ [(gPowersConst, 16)])

/-- The two vtables that a pool's thread reads at its start. -/
def threadNames : List (Label × Nat) := [(startVtableLabel, 32), (handleVtableLabel, 40)]

/-- **The check of the linked addresses**, on the sections `secs` of a layout: the image `I`, and the further read-only
objects `J`. -/
def linkedOk (secs : List (FlatSec Instr ConstExpr)) (I J : Image) : Bool :=
  let tab := labelTab secs
  let heads := headTab secs
  let free := pickTab (fun s ↦ !startsIn (rgKeys (otherRg I)) s) secs
  let tls := pickTab (startsIn (rgKeys (tlsRg I))) secs
  (roRg I).all (coverOk tab free) && (roRg J).all (coverOk tab free) && (ownRg I).all (spanOk heads) &&
    (tlsRg I).all (coverOk tab tls) &&
    I.statics.all (fun s ↦ Nat.blt 0 s.2) && I.aligns.all (alignOk tab) && J.aligns.all (alignOk tab) &&
    I.groups.all (groupOk tab) && (buildNames.all fun p ↦ threadNames.all (apartOk tab p)) &&
    [hrkPathError, dlogTableLabel, gPowTablesLabel].all (posOk tab) && alignOk tab (dlogTableLabel, 8) &&
    [(claimOnceVtableLabel, vtableCallMut + 8), (gPowInitVtableLabel, 40)].all (endOk tab) &&
    [inPrefixLabel, keccakHeadLabel].all (posOk tab) &&
    [(inPrefixLabel, 0), (keccakHeadLabel, 288), (strWriteVtLabel, 32)].all (secOk tab secs)

/-- The sections of a layout after the checked functions: the tables, the GOT slots and `X`. -/
def dataSecs (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) :
    List (FlatSec Instr ConstExpr) := (lay.rawSectionsExt spec X).drop spec.codeFns.length

/-! ## What the check gives -/

/-- **What the run of Prove takes of the linked addresses**:

- `link`: `LinkOk I`;
- `align`, `noWrap`, `got`, `off`, `gotOff`, `tlsOff`: these fields of `ObjectsAt I J`, `off` for the statics only;
- `build`: the body of `BuildLink`;
- `path`, `claim`, `gPow`: the other fields of `ProveLink`;
- `tableAt`, `tablePos`: with `path`, the fields of `ExecLink`;
- `tables`: `TABLES` is not at the address `0`. -/
structure LinkedFacts [Host] (I J : Image) : Prop where
  link : LinkOk I
  align : ∀ a ∈ J.aligns, (addrOf a.1).toNat % a.2 = 0
  noWrap : ∀ r ∈ J.readOnly, NoWrap r.1 r.2
  got : ∀ r ∈ J.readOnly, GotApart r.1 r.2
  off : ∀ r ∈ J.readOnly, ∀ w ∈ I.writable, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q
  gotOff : ∀ r ∈ J.readOnly, ∀ l ∈ I.got ++ I.weak, Apart r.1 r.2 (gotAddr l) 8
  tlsOff : ∀ l ∈ I.tls, ∀ r ∈ J.readOnly, Apart (addrOf l) 16 r.1 r.2
  build : ∀ r ∈ vtableRegions buildVtables ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
      (tableRegions buildTables' ++ [(addrOf gPowersConst, 16)]),
    ∀ v ∈ ([(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] : List (BitVec 64 × Nat)),
      Apart r.1 r.2 v.1 v.2
  path : addrOf hrkPathError ≠ 0
  claim : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)
  gPow : NoWrap (addrOf gPowInitVtableLabel) 40
  tableAt : (addrOf dlogTableLabel).toNat % 8 = 0
  tablePos : 0 < (addrOf dlogTableLabel).toNat
  tables : addrOf gPowTablesLabel ≠ 0

end

public section

/-! ## The lists are of the sections -/

private theorem labelsFrom_sound : ∀ {ds : Program} {ns : List Nat} {a k v : Nat}, (k, v) ∈ labelsFrom ds ns a →
    ∃ j l, ds[j]? = some (.label l) ∧ k = labelKey l ∧ v = a + ((ds.zipWith directiveBytes ns).take j).sum
  | [], _, _, _, _, h => by simp [labelsFrom] at h
  | d :: ds, [], _, _, _, h => by cases d <;> simp [labelsFrom] at h
  | d :: ds, n :: ns, a, k, v, h => by
    have step : (k, v) ∈ labelsFrom ds ns (a + directiveBytes d n) →
        ∃ j l, (d :: ds)[j]? = some (.label l) ∧ k = labelKey l ∧
          v = a + (((d :: ds).zipWith directiveBytes (n :: ns)).take j).sum := fun h ↦ by
      obtain ⟨j, l, h1, h2, h3⟩ := labelsFrom_sound h
      refine ⟨j + 1, l, by simpa using h1, h2, ?_⟩
      rw [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, h3, Nat.add_assoc]
    cases d with
    | instr i => simp [labelsFrom] at h
    | label l =>
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨0, l, rfl, rfl, by simp⟩
      · exact step h
    | _ => exact step h

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X secs : List (FlatSec Instr ConstExpr)}

theorem addrIn_at (hs : secs ⊆ lay.rawSectionsExt spec X) {l : Label} {a : Nat} (h : addrIn (labelTab secs) l = some a) :
    LabelAt spec lay X l a := by
  obtain ⟨⟨k, v⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk : Nat.beq (labelKey l) k = true := List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq (labelKey l) e.1) hf
  have hk := Nat.eq_of_beq_eq_true hk
  obtain ⟨s, hm, hv⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
  obtain ⟨j, l', h1, h2, h3⟩ := labelsFrom_sound hv
  obtain rfl := labelKey_inj (hk.trans h2)
  exact ⟨s, hs hm, j, h1, h3⟩

private theorem headKey_some {s : FlatSec Instr ConstExpr} {l : Label} (h : headKey s = some (labelKey l)) :
    ∃ rest, s.prog = .label l :: rest := by
  unfold headKey at h
  split at h
  · next l' rest hp =>
    obtain rfl := labelKey_inj (Option.some.inj h)
    exact ⟨rest, hp⟩
  · cases h

private theorem span_of_ok (hs : secs ⊆ lay.rawSectionsExt spec X) {r : Rg} (h : spanOk (headTab secs) r = true) :
    Span spec lay X r.1 (r.2.1 + r.2.2) := by
  obtain ⟨⟨k, n⟩, hm, h⟩ := List.any_eq_true.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨s, hsm, he⟩ := List.mem_filterMap.mp hm
  obtain ⟨k', hk, he⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have h1 : labelKey r.1 = k' := Nat.eq_of_beq_eq_true h1
  rw [← h1] at hk
  exact ⟨s, hs hsm, headKey_some hk, Nat.le_of_ble_eq_true h2⟩

private theorem covered_sound {free : List (Nat × Nat)} : ∀ {f lo hi : Nat}, covered free f lo hi = true →
    ∀ x, lo ≤ x → x < hi → ∃ e ∈ free, e.1 ≤ x ∧ x < e.2
  | 0, lo, hi, h, x, h1, h2 => absurd (Nat.le_of_ble_eq_true h) (by omega)
  | f + 1, lo, hi, h, x, h1, h2 => by
    unfold covered at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
    · split at h
      · next e he =>
        obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.mp
          (List.find?_some (p := fun e : Nat × Nat ↦ Nat.ble e.1 lo && Nat.blt lo e.2) he)
        by_cases hx : x < e.2
        · exact ⟨e, List.mem_of_find?_eq_some he, Nat.le_trans (Nat.le_of_ble_eq_true g1) h1, hx⟩
        · exact covered_sound h x (by omega) h2
      · cases h

private theorem pos_of_cover {tab free : List (Nat × Nat)} {r : Rg} (h : coverOk tab free r = true) : 0 < r.2.2 := by
  unfold coverOk at h
  split at h
  · exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1
  · cases h

private theorem cover_of_ok (hs : secs ⊆ lay.rawSectionsExt spec X) {p : FlatSec Instr ConstExpr → Bool} {r : Rg}
    (h : coverOk (labelTab secs) (pickTab p secs) r = true) : Cover spec lay X (fun s ↦ p s = true) r := by
  unfold coverOk at h
  split at h
  · next a ha =>
    obtain ⟨h0, hc⟩ := Bool.and_eq_true_iff.mp h
    have h0 : 0 < r.2.2 := Nat.le_of_ble_eq_true h0
    have key : ∀ x, a + r.2.1 ≤ x → x < a + r.2.1 + r.2.2 → ∃ s ∈ lay.rawSectionsExt spec X, p s = true ∧
        s.vaddr ≤ x ∧ x < s.vaddr + s.byteLen := fun x h1 h2 ↦ by
      obtain ⟨e, he, g1, g2⟩ := covered_sound hc x h1 h2
      obtain ⟨s, hsm, he⟩ := List.mem_filterMap.mp he
      cases hk : p s <;> rw [hk] at he
      · cases he
      · obtain rfl := Option.some.inj he
        exact ⟨s, hs hsm, hk, g1, g2⟩
    obtain ⟨s, h1, h2, h3, h4⟩ := key (a + r.2.1 + r.2.2 - 1) (by omega) (by omega)
    exact ⟨a, addrIn_at hs ha, ⟨s, h1, h2, by omega, by omega⟩, key⟩
  · cases h

/-! ## Each check on the host -/

private theorem align_of_ok (hs : secs ⊆ lay.rawSectionsExt spec X)
    {a : Label × Nat} (h : alignOk (labelTab secs) a = true) : ∃ v, LabelAt spec lay X a.1 v ∧ v < 2 ^ 64 ∧ v % a.2 = 0 := by
  unfold alignOk at h
  split at h
  · next v hv =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨v, addrIn_at hs hv, Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
  · cases h

private theorem pos_of_ok {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X) {l : Label}
    (h : posOk (labelTab secs) l = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    0 < (addrOf l).toNat := by
  unfold posOk at h
  split at h
  · next a ha =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have e := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX (addrIn_at hs ha) (Nat.le_of_ble_eq_true h2)
    rw [e]
    exact Nat.le_of_ble_eq_true h1
  · cases h

private theorem ne_zero_of_pos [Kraken.Labels] {l : Label} (h : 0 < (addrOf l).toNat) : addrOf l ≠ 0 := fun e ↦ by
  rw [e] at h
  exact absurd h (Nat.lt_irrefl 0)

private theorem noWrap_of_ok {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X)
    {p : Label × Nat} (h : endOk (labelTab secs) p = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    NoWrap (addrOf p.1) p.2 := by
  unfold endOk at h
  split at h
  · next a ha =>
    have h : a + p.2 < 2 ^ 64 := Nat.le_of_ble_eq_true h
    have e := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX (addrIn_at hs ha) (by omega)
    unfold NoWrap
    rw [e]
    exact Nat.le_of_lt h
  · cases h

private theorem apart_of_ok {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X)
    {p p' : Label × Nat} (h : apartOk (labelTab secs) p p' = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    Apart (addrOf p.1) p.2 (addrOf p'.1) p'.2 := by
  unfold apartOk at h
  split at h
  · next a b ha hb =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX (addrIn_at hs ha) (Nat.le_of_ble_eq_true h1)
    have e' := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX (addrIn_at hs hb) (Nat.le_of_ble_eq_true h2)
    unfold Apart
    rw [e, e']
    exact h3.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
  · cases h

private theorem sec_of_ok {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X)
    {p : Label × Nat} (h : secOk (labelTab secs) secs p = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ s ∈ lay.sortedSectionsExt spec X, Kraken.label! p.1 = Int64.ofNat s.vaddr ∧ (addrOf p.1).toNat = s.vaddr ∧
      p.2 ≤ s.byteLen := by
  unfold secOk at h
  split at h
  · next a ha =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have h1 : a < 2 ^ 64 := Nat.le_of_ble_eq_true h1
    have e := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX (addrIn_at hs ha) h1
    obtain ⟨s, hm, h2⟩ := List.any_eq_true.mp h2
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
    obtain rfl := Nat.eq_of_beq_eq_true h2
    refine ⟨s, (mem_sortByVaddr _ _).mpr (hs hm), ?_, e, Nat.le_of_ble_eq_true h3⟩
    refine Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (e.trans ?_))
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  · cases h

private theorem group_of_ok (hs : secs ⊆ lay.rawSectionsExt spec X)
    {g : List (Label × List UInt8) × List (Label × Nat)} (h : groupOk (labelTab secs) g = true) :
    ∃ A : Label → Nat, (∀ r ∈ groupRg g, LabelAt spec lay X r.1 (A r.1)) ∧ GroupNum A g := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨_, fun r hr ↦ ?_, of_decide_eq_true h2⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h1 r hr)
  rw [ha]
  exact addrIn_at hs ha

/-! ## Together -/

theorem dataSecs_sub : dataSecs spec lay X ⊆ lay.rawSectionsExt spec X := List.drop_subset _ _

private theorem not_startsIn {ks : List Nat} {s : FlatSec Instr ConstExpr} (h : startsIn ks s = false) {l : Label}
    (hl : labelKey l ∈ ks) (rest : Program) : s.prog ≠ .label l :: rest := fun hp ↦ by
  have : startsIn ks s = true := by
    unfold startsIn headKey
    rw [hp]
    exact List.any_eq_true.mpr ⟨_, hl, Nat.beq_refl _⟩
  rw [h] at this
  cases this

private theorem mem_own_got {I : Image} {l : Label} (h : l ∈ I.got ++ I.weak) : (gotLabel l, 0, 8) ∈ ownRg I :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, h, rfl⟩))

/-- No label begins a section of the `tls_index`es and is a label with a section of its own. -/
private theorem tls_head_ne {I : Image} (N : ImageNames I) {s : FlatSec Instr ConstExpr}
    (h : startsIn (rgKeys (tlsRg I)) s = true) {r : Rg} (hr : r ∈ ownRg I) (rest : Program) :
    s.prog ≠ .label r.1 :: rest := fun hp ↦ by
  unfold startsIn headKey at h
  rw [hp] at h
  obtain ⟨k, hk, e⟩ := List.any_eq_true.mp h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
  have e := labelKey_inj (Nat.eq_of_beq_eq_true e)
  simp only [ownRg, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · exact N.gotOff t (List.mem_append_right _ ht) r (by simpa [gotRg] using hr) e.symm
  · exact N.statics t (List.mem_append_right _ ht) r hr e.symm
  · exact N.got t (List.mem_append_left _ (List.mem_append_right _ ht)) r hr e.symm

/-- **The fields of `ObjectsAt I J` on linked addresses**, for read-only objects `J` in the sections `T`: the form of
`objects_of_layout` where tables may share bytes, and the `tls_index`es an address (`linkOk_of_cover`). -/
theorem objects_of_cover {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {T U : FlatSec Instr ConstExpr → Prop} {I J : Image}
    (hJ : ∀ r ∈ roRg J, Cover spec lay X T r) (hr0 : ∀ r ∈ roRg J, 0 < r.2.2)
    (ht : ∀ r ∈ tlsRg I, Cover spec lay X U r) (hs : ∀ r ∈ ownRg I, Span spec lay X r.1 (r.2.1 + r.2.2))
    (hT : ∀ s, T s → ∀ r ∈ ownRg I, ∀ rest, s.prog ≠ .label r.1 :: rest) (hTU : ∀ s, T s → ¬ U s)
    (h0 : ∀ s ∈ I.statics, 0 < s.2) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    (∀ r ∈ J.readOnly, NoWrap r.1 r.2) ∧ (∀ r ∈ J.readOnly, GotApart r.1 r.2) ∧
      (∀ r ∈ J.readOnly, ∀ w ∈ I.writable, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q) ∧
      (∀ r ∈ J.readOnly, ∀ l ∈ I.got ++ I.weak, Apart r.1 r.2 (gotAddr l) 8) ∧
      ∀ l ∈ I.tls, ∀ r ∈ J.readOnly, Apart (addrOf l) 16 r.1 r.2 := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  have fo : ∀ {r}, r ∈ ownRg I → r.Fits := fun {r} h ↦ span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX (hs r h)
  have off : ∀ g ∈ roRg J, ∀ r ∈ ownRg I, 0 < r.2.2 → g.Off r := fun g hg r hr h0 ↦
    cover_off hX (hJ g hg) (hs r hr) (fun s hs ↦ hT s hs r hr) h0
  refine ⟨fun r h ↦ ?_, fun r h ↦ ?_, fun r h w hw q hq ↦ ?_, fun r h l hl ↦ ?_, fun l hl r h ↦ ?_⟩
  all_goals obtain ⟨g, hg, rfl⟩ := readOnly_at h
  all_goals have fg := cover_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX (hJ g hg)
  · exact Rg.at_noWrap fg
  · refine Rg.gotApart fg fun s hs' ↦ ?_
    have hm : s ∈ ownRg I := List.mem_append_right _ hs'
    refine ⟨fo hm, off g hg s hm ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hs'
    exact Nat.succ_pos _
  · obtain ⟨g', hg', rfl⟩ := writable_at hw
    have hm : g' ∈ ownRg I := List.mem_append_left _ (List.mem_append_right _ hg')
    refine Rg.not_both fg (fo hm) (off g hg g' hm ?_) hq
    obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hg'
    exact h0 s hs'
  · have := Rg.at_apart fg (fo (mem_own_got hl)) (off g hg _ (mem_own_got hl) (Nat.succ_pos _))
    rwa [Rg.at_zero (gotLabel l)] at this
  · have hl' : (l, 0, 16) ∈ tlsRg I := List.mem_map.mpr ⟨l, hl, rfl⟩
    have := Rg.at_apart (cover_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX (ht _ hl')) fg
      (cover_cover_off hX (hJ g hg) (ht _ hl') hTU (hr0 g hg) (Nat.succ_pos _)).symm
    rwa [Rg.at_zero l] at this

private theorem build_of_ok {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X)
    (h : (buildNames.all fun p ↦ threadNames.all (apartOk (labelTab secs) p)) = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ r ∈ vtableRegions buildVtables ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
        (tableRegions buildTables' ++ [(addrOf gPowersConst, 16)]),
      ∀ v ∈ ([(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] : List (BitVec 64 × Nat)),
        Apart r.1 r.2 v.1 v.2 := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  have e : vtableRegions buildVtables ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
      (tableRegions buildTables' ++ [(addrOf gPowersConst, 16)]) = buildNames.map fun p ↦ (addrOf p.1, p.2) := by
    simp only [buildNames, tableRegions, vtableRegions, List.map_append, List.map_map]
    rfl
  have e' : ([(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] : List (BitVec 64 × Nat)) =
      threadNames.map fun p ↦ (addrOf p.1, p.2) := rfl
  rw [e, e']
  intro r hr v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hv
  exact apart_of_ok (Lb := Lb) (Rf := Rf) (tp := tp) hX hs (List.all_eq_true.mp (List.all_eq_true.mp h p hp) p' hp')

/-- **The facts on linked addresses, from the check.** -/
theorem linkedFacts_of_ok {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X) {I J : Image}
    (N : ImageNames I) (h : linkedOk secs I J = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    LinkedFacts I J := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  simp only [linkedOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, ct⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, -⟩, -⟩ := h
  have hsp := fun r hr ↦ span_of_ok hs (List.all_eq_true.mp c3 r hr)
  have h0 : ∀ s ∈ I.statics, 0 < s.2 := fun s hs ↦ Nat.le_of_ble_eq_true (List.all_eq_true.mp c4 s hs)
  have hf : ∀ s, (!startsIn (rgKeys (otherRg I)) s) = true → startsIn (rgKeys (otherRg I)) s = false := fun s h ↦ by
    simpa using h
  have hT : ∀ s, (!startsIn (rgKeys (otherRg I)) s) = true → ∀ r ∈ ownRg I, ∀ rest, s.prog ≠ .label r.1 :: rest :=
    fun s h r hr ↦ not_startsIn (hf s h) (List.mem_map.mpr ⟨r, List.mem_append_right _ hr, rfl⟩)
  have hTU : ∀ s, (!startsIn (rgKeys (otherRg I)) s) = true → ¬ startsIn (rgKeys (tlsRg I)) s = true := fun s h hu ↦ by
    have h := hf s h
    unfold startsIn at h hu
    split at hu
    · next k hk =>
      rw [hk] at h
      obtain ⟨x, hx, e⟩ := List.any_eq_true.mp hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact absurd e (List.any_eq_false.mp h _ (List.mem_map.mpr ⟨t, List.mem_append_left _ ht, rfl⟩))
    · cases hu
  have ht := fun r hr ↦ cover_of_ok hs (List.all_eq_true.mp ct r hr)
  obtain ⟨o1, o2, o3, o4, o5⟩ :=
    objects_of_cover hX (fun r hr ↦ cover_of_ok hs (List.all_eq_true.mp c2 r hr))
      (fun r hr ↦ pos_of_cover (List.all_eq_true.mp c2 r hr)) ht hsp hT hTU h0
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at c9 c11
  have p1 := pos_of_ok (Lb := Lb) (Rf := Rf) (tp := tp) hX hs c9.1
  have p2 := pos_of_ok (Lb := Lb) (Rf := Rf) (tp := tp) hX hs c9.2.1
  have p3 := pos_of_ok (Lb := Lb) (Rf := Rf) (tp := tp) hX hs c9.2.2
  have w1 := noWrap_of_ok (Lb := Lb) (Rf := Rf) (tp := tp) hX hs c11.1
  have w2 := noWrap_of_ok (Lb := Lb) (Rf := Rf) (tp := tp) hX hs c11.2
  refine ⟨?_, fun a ha ↦ ?_, o1, o2, o3, o4, o5, build_of_ok (Lb := Lb) (Rf := Rf) (tp := tp) hX hs c8, ne_zero_of_pos p1, w1, w2, ?_, p2,
    ne_zero_of_pos p3⟩
  · exact linkOk_of_cover hX N (fun r hr ↦ cover_of_ok hs (List.all_eq_true.mp c1 r hr))
      (fun r hr ↦ pos_of_cover (List.all_eq_true.mp c1 r hr)) ht hsp
      (fun s h ↦ h.elim (hT s) fun h r hr ↦ tls_head_ne N h hr) hTU h0
      (fun a ha ↦ align_of_ok hs (List.all_eq_true.mp c5 a ha)) fun g hg ↦ group_of_ok hs (List.all_eq_true.mp c7 g hg)
  · obtain ⟨v, hv, hlt, hm⟩ := align_of_ok hs (List.all_eq_true.mp c6 a ha)
    rw [labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hv hlt]
    exact hm
  · obtain ⟨v, hv, hlt, hm⟩ := align_of_ok hs c10
    have e := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hv hlt
    rw [e]
    exact hm

/-- **The body of `LayoutSecs`, from the check.** -/
theorem layoutSecs_of_ok {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X) {I J : Image}
    (h : linkedOk secs I J = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ p q v, flatSecsOk (lay.flatLayoutExt spec X) (lay.sortedSectionsExt spec X) 0 = true ∧
      p ∈ lay.sortedSectionsExt spec X ∧ q ∈ lay.sortedSectionsExt spec X ∧ v ∈ lay.sortedSectionsExt spec X ∧
      Kraken.label! inPrefixLabel = Int64.ofNat p.vaddr ∧ Kraken.label! keccakHeadLabel = Int64.ofNat q.vaddr ∧
      Kraken.label! strWriteVtLabel = Int64.ofNat v.vaddr ∧ 0 < p.vaddr ∧ 0 < q.vaddr ∧
      288 ≤ q.byteLen ∧ 32 ≤ v.byteLen := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  simp only [linkedOk, Bool.and_eq_true] at h
  obtain ⟨⟨-, c1⟩, c2⟩ := h
  have ps := fun l hl ↦ pos_of_ok (Lb := Lb) (Rf := Rf) (tp := tp) hX hs (List.all_eq_true.mp c1 l hl)
  have ss := fun p hp ↦ sec_of_ok (Lb := Lb) (Rf := Rf) (tp := tp) hX hs (List.all_eq_true.mp c2 p hp)
  obtain ⟨p, p1, p2, p3, -⟩ := ss _ List.mem_cons_self
  obtain ⟨q, q1, q2, q3, q4⟩ := ss _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨v, v1, v2, -, v4⟩ := ss _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨p, q, v, sections_ok hX, p1, q1, v1, p2, q2, v2, ?_, ?_, q4, v4⟩
  · rw [← p3]
    exact ps _ List.mem_cons_self
  · rw [← q3]
    exact ps _ (List.mem_cons_of_mem _ List.mem_cons_self)

end

#guard_axioms objects_of_cover
#guard_axioms linkedFacts_of_ok
#guard_axioms layoutSecs_of_ok

end ProverAsm.Runtime.X64
