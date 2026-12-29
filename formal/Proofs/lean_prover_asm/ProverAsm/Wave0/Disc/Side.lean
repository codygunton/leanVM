import ProverAsm.Wave0.Disc.Gen.ScAll
import ProverAsm.Wave0.Cert.FinTable

/-!
# The scans against the layout's tables (depends on the pinned lists)

Kernel checks on keys: the slots in the search's order, each table reference against the label tree, and for each table the
place that names it.
-/

namespace Wave0.Disc

noncomputable section

open Lean Meta Elab Command NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Cert Wave0.Host ProverAsm.Statement ProverAsm.Statement.X64

/-! ## The places, by execution -/

abbrev Tbs := List (Label × List RelroItem)

def symName : RelroItem → Option Label | .sym l => some l | _ => none
def anyName : RelroItem → Option Label | .sym l | .rel32 l => some l | _ => none

/-- The item `j` of the table `i` names the key `k`. -/
def itemK (f : RelroItem → Option Label) (ts : Tbs) (k i j : Nat) : Bool :=
  match ts[i]? with
  | some t => match t.2[j]? with
    | some x => match f x with
      | some l => Nat.beq (labelKey l) k
      | none => false
    | none => false
  | none => false

/-- The pairs of a literal list. -/
partial def pairsOf (e : Expr) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  if e.isAppOfArity ``List.cons 3 then
    let p := e.appFn!.appArg!
    pairsOf e.appArg! (((p.appFn!.appArg!.rawNatLit?).getD 0, (p.appArg!.rawNatLit?).getD 0) :: acc)
  else acc.reverse

/-- The table references of the function `i`, from its certificate's literals. -/
def refsLit (i : Nat) : TermElabM (List (Nat × Nat)) := do
  let mut r := []
  let mut k := 0
  while (← getEnv).contains (`Wave0.Disc.ScG ++ Name.mkSimple s!"t_{i}_{k}") do
    let some v := (← getConstInfo (`Wave0.Disc.ScG ++ Name.mkSimple s!"t_{i}_{k}")).value? | throwError "literal"
    r := r ++ pairsOf v []
    k := k + 1
  return r

def places (f : RelroItem → Option Label) (ts : Tbs) : Std.HashMap Nat (Nat × Nat) := Id.run do
  let mut m := {}
  for (t, i) in ts.zipIdx do
    for (x, j) in t.2.zipIdx do
      if let some l := f x then
        unless m.contains (labelKey l) do m := m.insert (labelKey l) (i, j)
  return m

run_cmd liftTermElabM do
  let mut m : Std.HashMap Nat (Nat × Nat) := {}
  for j in List.range pinnedSpec.codeFns.length do
    for (q, p) in (← refsLit j).zipIdx do
      unless m.contains q.1 do m := m.insert q.1 (j, p)
  let ks := (pinnedSpec.rodataSecs.map (·.1) ++ pinnedSpec.relroSecs.map (·.1) ++ pinnedSpec.dataSecs.map (·.1)).map labelKey
  let dec (n : Name) (m : Std.HashMap Nat (Nat × Nat)) (ks : List Nat) : TermElabM Unit := do
    let xs := ks.filterMap fun k => m[k]?.map fun p => (k, p.1, p.2)
    addDecl (.defnDecl (mkDefinitionValEx n [] (mkConst ``KTree) (← treeE xs) .abbrev .safe [n]))
    logInfo m!"{n}: {xs.length} of {ks.length}"
  dec `Wave0.Disc.byCode m ks
  let left := ks.filter fun k => !m.contains k
  dec `Wave0.Disc.byStatic (places symName pinnedSpec.dataSecs) left
  dec `Wave0.Disc.byRel (places symName pinnedSpec.relroSecs) left
  dec `Wave0.Disc.byAny (places anyName pinnedSpec.relroSecs) left

/-! ## The checks -/

noncomputable def codeP (k : Nat) : Bool := match byCode.get k with | some (j, p) => namedK klAll k j p | none => false
def itemP (T : KTree) (f : RelroItem → Option Label) (ts : Tbs) (k : Nat) : Bool :=
  match T.get k with | some (i, j) => itemK f ts k i j | none => false

/-- The table that the item names it from is itself named by code or by a static. -/
noncomputable def fromRel (k : Nat) : Bool := match byRel.get k with
  | some (i, j) => itemK symName pinnedSpec.relroSecs k i j && (match pinnedSpec.relroSecs[i]? with
    | some t => codeP (labelKey t.1) || itemP byStatic symName pinnedSpec.dataSecs (labelKey t.1)
    | none => false)
  | none => false

noncomputable def gotK : List Nat := gotLit.map (·.1)

/-- The search's fold, each state evaluated before the next step. -/
def runK : KL → KL → KL
  | [], m => m
  | q :: l, m => bif m.any (fun r => Nat.beq r.1 q.1) then runK l m else runK l (q :: m)

theorem runK_eq : ∀ l m : KL, runK l m = l.foldl addNew m
  | [], _ => rfl
  | q :: l, m => by
    have e : (m.find? (fun r => r.1 == q.1)).isNone = !m.any fun r => Nat.beq r.1 q.1 := by
      rw [← Option.not_isSome, List.isSome_find?]
      rfl
    rw [runK, List.foldl_cons, addNew, e]
    cases m.any fun r => Nat.beq r.1 q.1 with
    | true => exact runK_eq l m
    | false => exact runK_eq l (q :: m)

#kernel_true sd_slots : klAll.all fun l => l.1.all fun q => slotK gotK q.1
#kernel_true sd_order : pairsEq (runK (slotRun gotK klAll) []) gotLit.reverse
#kernel_true sd_names : lay0.gotAddrs.all fun p => !(p.1.toList.elem '@')
#kernel_true sd_refs : klAll.all fun l => l.2.all (refK labels0)
#kernel_true sd_data : pinnedSpec.dataSecs.all fun t => codeP (labelKey t.1)
#kernel_true sd_relro : pinnedSpec.relroSecs.all fun t => codeP (labelKey t.1) ||
  itemP byStatic symName pinnedSpec.dataSecs (labelKey t.1) || fromRel (labelKey t.1)
#kernel_true sd_rodata : roLit.all fun q => codeP q.1 || itemP byAny anyName pinnedSpec.relroSecs q.1
#kernel_true sd_low : lay0.dataAddrs.all fun a => Nat.blt a (2 ^ 31)
#kernel_true sd_len : Nat.blt 0 pinnedSpec.relroSecs.length

/-! ## The facts -/

attribute [local irreducible] proverX64ElfSpec klAll byCode byStatic byRel byAny labels0 roLit gotLit imgTree lay0 wave0 st0 r0 plt0

abbrev R0 : Fns → Refs := tablesOf elf0

theorem fns0 : fnsOf pinnedSpec lay0 = (pinnedSpec.codeFns.zip lay0.codeAddrs).zip lay0.instrSizes := rfl

theorem codeP_named {l : Label} (h : codeP (labelKey l) = true) : ByCode pinnedSpec lay0 R0 l := by
  unfold codeP at h
  split at h
  · exact scs_all.named h
  · cases h

theorem itemK_mem {f : RelroItem → Option Label} {ts : Tbs} {l : Label} {i j : Nat} (h : itemK f ts (labelKey l) i j = true) :
    ∃ t, ts[i]? = some t ∧ ∃ x ∈ t.2, f x = some l := by
  unfold itemK at h
  split at h
  · rename_i t ht
    split at h
    · rename_i x hx
      split at h
      · rename_i m hm
        exact ⟨t, ht, x, List.mem_of_getElem? hx, by rw [hm, labelKey_inj (Nat.eq_of_beq_eq_true h)]⟩
      · cases h
    · cases h
  · cases h

theorem itemP_mem {T : KTree} {f : RelroItem → Option Label} {ts : Tbs} {l : Label} (h : itemP T f ts (labelKey l) = true) :
    ∃ t ∈ ts, ∃ x ∈ t.2, f x = some l := by
  unfold itemP at h
  split at h
  · obtain ⟨t, ht, hx⟩ := itemK_mem h
    exact ⟨t, List.mem_of_getElem? ht, hx⟩
  · cases h

theorem symName_eq {x : RelroItem} {l : Label} (h : symName x = some l) : x = .sym l := by
  cases x <;> simp [symName] at h
  rw [h]

theorem anyName_eq {x : RelroItem} {l : Label} (h : anyName x = some l) : x = .sym l ∨ x = .rel32 l := by
  cases x <;> simp [anyName] at h <;> simp [h]

theorem data0Named : ∀ t ∈ pinnedSpec.dataSecs, ByCode pinnedSpec lay0 R0 t.1 := fun t ht =>
  codeP_named (List.all_eq_true.mp sd_data t ht)

theorem reach_mono {spec : X64ElfSpec} {D : Label → Prop} {l : Label} {n : Nat} (h : Reach spec D n l) :
    ∀ m, Reach spec D (n + m) l
  | 0 => h
  | m + 1 => .inl (reach_mono h m)

theorem reach_of {spec : X64ElfSpec} {D : Label → Prop} {l : Label} {n : Nat} (h : Reach spec D 0 l ∨ Reach spec D 1 l)
    (hn : 0 < n) : Reach spec D n l := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases h with h | h
  · rw [← Nat.zero_add (m + 1)]
    exact reach_mono h (m + 1)
  · rw [Nat.add_comm]
    exact reach_mono h m

theorem static_named {l : Label} (h : itemP byStatic symName pinnedSpec.dataSecs (labelKey l) = true) :
    ∃ s ∈ pinnedSpec.dataSecs, .sym l ∈ s.2 := by
  obtain ⟨t, ht, x, hx, e⟩ := itemP_mem h
  rw [symName_eq e] at hx
  exact ⟨t, ht, hx⟩

theorem relro0Named : ∀ t ∈ pinnedSpec.relroSecs, Reach pinnedSpec
    (fun l => ByCode pinnedSpec lay0 R0 l ∨ ∃ s ∈ pinnedSpec.dataSecs, .sym l ∈ s.2) pinnedSpec.relroSecs.length t.1 := by
  have base : ∀ {l : Label}, (codeP (labelKey l) || itemP byStatic symName pinnedSpec.dataSecs (labelKey l)) = true →
      ByCode pinnedSpec lay0 R0 l ∨ ∃ s ∈ pinnedSpec.dataSecs, .sym l ∈ s.2 := by
    intro l h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .inl (codeP_named h)
    · exact .inr (static_named h)
  intro t ht
  have h := List.all_eq_true.mp sd_relro t ht
  refine reach_of ?_ (Nat.blt_eq.mp sd_len)
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl (base h)
  · refine .inr (.inr ?_)
    unfold fromRel at h
    split at h
    · rename_i i j _
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨u, hu, x, hx, e⟩ := itemK_mem h1
      rw [hu] at h2
      rw [symName_eq e] at hx
      exact ⟨u, List.mem_of_getElem? hu, base h2, hx⟩
    · cases h

theorem rodata0Named : ∀ x ∈ pinnedSpec.rodataSecs.zip lay0.rodataAddrs, ByCode pinnedSpec lay0 R0 x.1.1 ∨
    (∃ t ∈ pinnedSpec.relroSecs, .sym x.1.1 ∈ t.2 ∨ .rel32 x.1.1 ∈ t.2) ∨
    ((x64UnreadTables pinnedSpec).contains x.1.1 = true ∧
      findX64BytesInLoads elf0 x.1.2 (pinnedSpec.rodataAlign x.1.1) = some x.2) := by
  intro x hx
  have hm : (labelKey x.1.1, x.2, x.1.2.length) ∈ roLit := by
    rw [← ro_lit]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have h := List.all_eq_true.mp sd_rodata _ hm
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl (codeP_named h)
  · obtain ⟨t, ht, y, hy, e⟩ := itemP_mem h
    refine .inr (.inl ⟨t, ht, ?_⟩)
    rcases anyName_eq e with e | e <;> rw [e] at hy
    · exact .inl hy
    · exact .inr hy

theorem got_slots : lay0.gotAddrs.map slotKey = gotLit := pairsEq_eq got_keys

theorem gots0 : ((fnsOf pinnedSpec lay0).flatMap (slotsOf elf0)).foldl addNew [] = lay0.gotAddrs.reverse := by
  refine scs_all.gots got_slots rfl (fun p hp => ?_) (fun l hl q hq => ?_) ((runK_eq _ _).symm.trans (pairsEq_eq sd_order))
  · have h := List.all_eq_true.mp sd_names p hp
    simpa using h
  · exact List.all_eq_true.mp (List.all_eq_true.mp sd_slots l hl) q hq

#print axioms relro0Named
#print axioms rodata0Named
#print axioms gots0

end

end Wave0.Disc
