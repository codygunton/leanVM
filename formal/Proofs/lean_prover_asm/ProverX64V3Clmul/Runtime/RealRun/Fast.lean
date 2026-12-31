module

public import ProverX64V3Clmul.Runtime.RealRun.Check
public import ProverX64V3Clmul.Runtime.RealRun.Cache

/-!
# The host's labels and addresses, evaluated fast

A record's host has some 450,000 directives. Kraken's definitions of the address of a directive and of a label read the sizes by position in a list, which takes hours there. Here are
functions that go through the program once, each with the proof that it is the same function; `csimp` makes compiled code use them:

- `addrOfFast` for `Host.addrOf`, `labelsFast` for the host's `Labels`, `placedFast` for `placedB`.
- `FHost`: a host with its table of labels, made once for all rows.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64

@[expose] public section

/-- `Kraken.Layout.size` of the directive `d` at the place `i`. -/
def sizeD (sz al : Nat → Nat) (i : Nat) : Directive → Nat
  | .instr _ => sz i
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word n _ => n
  | .align _ _ => al i
  | .nop _ => sz i
  | .nops n => n

/-- `acc` and the sizes of the first `k` directives of the list, which begins at the place `i`. -/
def sizeTo (sz al : Nat → Nat) : List Directive → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | _ :: _, _, 0, acc => acc
  | d :: ds, i, k + 1, acc => sizeTo sz al ds (i + 1) k (acc + sizeD sz al i d)

def addrOfFast [h : Host] (k : Nat) : Int64 := h.layout.start + .ofNat (sizeTo h.layout.instrSize h.layout.alignSize h.prog 0 k 0)

/-- The table with the entry `v` for the label `d`, if `d` is a label and has none. -/
def addLabel (t : Std.HashMap Label (Nat × Int64)) (d : Directive) (v : Nat × Int64) : Std.HashMap Label (Nat × Int64) :=
  match d with
  | .label l => if t.contains l then t else t.insert l v
  | _ => t

/-- **The first place of each label, and its address.** The list begins at the place `i`, `n` bytes after `start`. -/
def walk (start : Int64) (sz al : Nat → Nat) : List Directive → Nat → Nat → Std.HashMap Label (Nat × Int64) → Std.HashMap Label (Nat × Int64)
  | [], _, _, t => t
  | d :: ds, i, n, t =>
    walk start sz al ds (i + 1) (n + sizeD sz al i d) (addLabel t d (i, start + .ofNat n))

def makeTable (h : Host) : Std.HashMap Label (Nat × Int64) := walk h.layout.start h.layout.instrSize h.layout.alignSize h.prog 0 0 {}

initialize tableRef : IO.Ref (Option (Host × Std.HashMap Label (Nat × Int64))) ← IO.mkRef none

unsafe def tableCached (h : Host) : Std.HashMap Label (Nat × Int64) := cached tableRef makeTable h

/-- The table of the host; compiled code makes it once for a host. -/
@[implemented_by tableCached] def labelTable (h : Host) : Std.HashMap Label (Nat × Int64) := makeTable h

@[instance_reducible, noinline]
def labelsOf (t : Std.HashMap Label (Nat × Int64)) : Kraken.Labels where
  label? l := (t.get? l).map (·.2)

/-- The host's labels from its table. It is always put in place at the use: compiled on its own, it would be a function of the label that makes the table at each call. -/
@[instance_reducible, inline]
def labelsFast [h : Host] : Kraken.Labels := labelsOf (labelTable h)

/-- `labelFirst` from the table. -/
def firstFast (t : Std.HashMap Label (Nat × Int64)) (n : Nat) : Directive → Bool
  | .label l => (t.get? l).map (·.1) == some n
  | _ => true

/-- `Placed F k` from the table: the code is there, and each of its labels is the first of its name. -/
def placedAtFast (h : Host) (t : Std.HashMap Label (Nat × Int64)) (F : List Directive) (k : Nat) : Bool :=
  decide (F <+: h.prog.drop k) && F.zipIdx.all fun (d, j) ↦ firstFast t (k + j) d

def placeFast (t : Std.HashMap Label (Nat × Int64)) (F : List Directive) : Option Nat :=
  match F.head? with
  | some (.label l) => (t.get? l).map (·.1)
  | _ => none

def placedFast [h : Host] (F : List Directive) : Bool :=
  let t := labelTable h
  match placeFast t F with
  | some k => placedAtFast h t F k
  | none => false

/-- **A host with its table of labels.** -/
structure FHost where
  host : Host
  tab : Std.HashMap Label (Nat × Int64)
  tab_eq : tab = labelTable host

def FHost.of (h : Host) : FHost := ⟨h, labelTable h, rfl⟩

end

public section

variable [h : Host]

theorem sizeD_eq {i : Nat} {d : Directive} (hd : h.prog[i]? = some d) : sizeD h.layout.instrSize h.layout.alignSize i d = h.layout.size i := by
  unfold Kraken.Layout.size
  rw [hd]
  cases d <;> rfl

omit h in
theorem getElem?_of_drop {l : List Directive} {i : Nat} {d : Directive} {ds : List Directive} (hs : l.drop i = d :: ds) : l[i]? = some d := by
  have := congrArg (·[0]?) hs
  simpa [List.getElem?_drop] using this

omit h in
theorem drop_succ_of {l : List Directive} {i : Nat} {d : Directive} {ds : List Directive} (hs : l.drop i = d :: ds) : l.drop (i + 1) = ds := by
  rw [← List.tail_drop, hs]; rfl

theorem sizeBefore_step {i : Nat} {d : Directive} (hd : h.prog[i]? = some d) :
    Host.exe.sizeBefore (i + 1) = Host.exe.sizeBefore i + sizeD h.layout.instrSize h.layout.alignSize i d := by
  rw [sizeD_eq hd]
  exact Kraken.Executable.sizeBefore_succ _ (c := { directive := d, size := h.layout.size i }) (by rw [Host.exe_getElem?, hd]; rfl)

theorem sizeBefore_end {i k : Nat} (hs : h.prog.drop i = []) : Host.exe.sizeBefore (i + k) = Host.exe.sizeBefore i := by
  have hl : Host.exe.program.length ≤ i := by
    have := List.drop_eq_nil_iff.mp hs
    simpa [Host.exe, Kraken.Layout.apply] using this
  unfold Kraken.Executable.sizeBefore
  rw [List.take_of_length_le hl, List.take_of_length_le (by omega)]

theorem sizeTo_eq : ∀ (ds : List Directive) (i k acc : Nat), h.prog.drop i = ds → acc = Host.exe.sizeBefore i →
    sizeTo h.layout.instrSize h.layout.alignSize ds i k acc = Host.exe.sizeBefore (i + k)
  | [], i, k, acc, hs, ha => by rw [sizeTo, sizeBefore_end hs, ha]
  | d :: ds, i, 0, acc, _, ha => by rw [sizeTo, ha, Nat.add_zero]
  | d :: ds, i, k + 1, acc, hs, ha => by
    rw [sizeTo, sizeTo_eq ds (i + 1) k _ (drop_succ_of hs) (by rw [sizeBefore_step (getElem?_of_drop hs), ha])]
    congr 1; omega

theorem addrOf_eq (k : Nat) : Host.addrOf k = addrOfFast k := by
  unfold addrOfFast
  rw [sizeTo_eq h.prog 0 k 0 rfl (by simp [Kraken.Executable.sizeBefore]), Nat.zero_add]
  rfl

omit h in
theorem addLabel_get? (t : Std.HashMap Label (Nat × Int64)) (d : Directive) (v : Nat × Int64) (l : Label) :
    (addLabel t d v).get? l = (t.get? l).or (if d.isLabel l = true then some v else none) := by
  cases d with
  | label l' =>
    show (if t.contains l' = true then t else t.insert l' v).get? l = (t.get? l).or (if (l' == l) = true then some v else none)
    by_cases he : l' = l
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Std.HashMap.get?_eq_getElem?]
      by_cases hc : l' ∈ t
      · rw [ite_eq_left (Std.HashMap.mem_iff_contains.mp hc), Std.HashMap.getElem?_eq_some_getElem hc]; rfl
      · rw [ite_eq_right (fun h' ↦ hc (Std.HashMap.mem_iff_contains.mpr h')), Std.HashMap.getElem?_insert_self, Std.HashMap.getElem?_eq_none hc]; rfl
    · have hb : (l' == l) = false := beq_false_of_ne he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.or_none, Std.HashMap.get?_eq_getElem?]
      split
      · rfl
      · rw [Std.HashMap.getElem?_insert, hb]; rfl
  | _ => simp [addLabel, Kraken.Directive.isLabel]

theorem walk_get? (l : Label) : ∀ (ds : List Directive) (i n : Nat) (t : Std.HashMap Label (Nat × Int64)), h.prog.drop i = ds → n = Host.exe.sizeBefore i →
    (walk h.layout.start h.layout.instrSize h.layout.alignSize ds i n t).get? l =
      (t.get? l).or ((ds.findIdx? (·.isLabel l)).map fun j ↦ (i + j, Host.addrOf (i + j)))
  | [], i, n, t, _, _ => by simp [walk]
  | d :: ds, i, n, t, hs, hn => by
    have ha : h.layout.start + .ofNat n = Host.addrOf i := by rw [hn]; rfl
    have hm : ∀ o : Option Nat, (o.map fun j ↦ j + 1).map (fun j ↦ (i + j, Host.addrOf (i + j))) =
        o.map fun j ↦ (i + 1 + j, Host.addrOf (i + 1 + j)) := by
      intro o; cases o with
      | none => rfl
      | some j => simp only [Option.map_some, show i + (j + 1) = i + 1 + j by omega]
    rw [walk, walk_get? l ds (i + 1) _ _ (drop_succ_of hs) (by rw [sizeBefore_step (getElem?_of_drop hs), hn]), addLabel_get?, List.findIdx?_cons, Option.or_assoc]
    congr 1
    cases d.isLabel l with
    | true => simp only [↓reduceIte, Option.some_or, Option.map_some, Nat.add_zero, ha]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.none_or]; exact (hm _).symm

theorem labelTable_get? (l : Label) : (labelTable h).get? l = (h.prog.findIdx? (·.isLabel l)).map fun j ↦ (j, Host.addrOf j) := by
  unfold labelTable makeTable
  rw [walk_get? l h.prog 0 0 {} rfl (by simp [Kraken.Executable.sizeBefore])]
  simp

theorem label?_eq (l : Label) : (instLabelsOfHost.label? l : Option Int64) = ((labelTable h).get? l).map (·.2) := by
  rw [labelTable_get?]
  cases hk : h.prog.findIdx? (·.isLabel l) with
  | some k => exact Kraken.label?_eq_some_addrOf hk
  | none =>
    show Host.exe.withAddresses.findSome? _ = none
    rw [List.findSome?_eq_none_iff]
    intro x hx
    have hm : x.toSized ∈ Host.exe.program := by
      have := List.mem_map_of_mem (f := (·.toSized)) hx
      rwa [show Host.exe = ⟨Host.exe.startAddr, Host.exe.program⟩ from rfl, Kraken.Executable.withAddresses_map_snd] at this
    have hp : x.directive ∈ h.prog := by
      have := List.mem_map_of_mem (f := (·.directive)) hm
      rwa [show Host.exe.program.map (·.directive) = h.prog from Kraken.Layout.map_directive_apply h.prog] at this
    have hf := (List.findIdx?_eq_none_iff.mp hk) _ hp
    simp [hf]

theorem labels_eq : (instLabelsOfHost : Kraken.Labels) = labelsOf (labelTable h) := by
  have : ∀ {L L' : Kraken.Labels}, (∀ l, L.label? l = L'.label? l) → L = L' := by
    rintro ⟨f⟩ ⟨g⟩ hfg; congr; funext l; exact hfg l
  exact this label?_eq

theorem findIdx?_label (l : Label) : h.prog.findIdx? (· = .label l) = ((labelTable h).get? l).map (·.1) := by
  rw [labelTable_get?, Option.map_map]
  have : (fun d : Directive ↦ decide (d = .label l)) = (·.isLabel l) := by
    funext d
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Kraken.Directive.isLabel_iff]
  rw [this]
  cases h.prog.findIdx? (·.isLabel l) <;> rfl

theorem placeFast_eq (F : List Directive) : placeOf F = placeFast (labelTable h) F := by
  unfold placeOf placeFast
  cases F.head? with
  | none => rfl
  | some d =>
    cases d with
    | label l => exact findIdx?_label l
    | _ => rfl

theorem placedAtFast_iff (F : List Directive) (k : Nat) : placedAtFast h (labelTable h) F k = true ↔ Placed F k := by
  unfold placedAtFast Placed
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  have one : ∀ j d, firstFast (labelTable h) (k + j) d = true ↔ labelFirst k j d := by
    intro j d
    cases d with
    | label l => rw [labelFirst, findIdx?_label, firstFast, beq_iff_eq]
    | _ => exact iff_of_true rfl trivial
  refine and_congr Iff.rfl ⟨fun ha j hj ↦ ?_, fun ha x hx ↦ ?_⟩
  · exact (one j _).mp (ha (F[j], j) (by rw [List.mem_zipIdx_iff_getElem?]; exact List.getElem?_eq_getElem hj))
  · rw [List.mem_zipIdx_iff_getElem?] at hx
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hx
    exact (one x.2 x.1).mpr (he ▸ ha x.2 hj)

theorem placedFast_eq (F : List Directive) : placedB F = placedFast F := by
  show (match placeOf F with | some k => decide (Placed F k) | none => false) =
    (match placeFast (labelTable h) F with | some k => placedAtFast h (labelTable h) F k | none => false)
  rw [placeFast_eq]
  cases placeFast (labelTable h) F with
  | none => rfl
  | some k => exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, placedAtFast_iff])

end

public section

@[csimp] theorem addrOf_csimp : @Host.addrOf = @addrOfFast := by funext h k; exact addrOf_eq k

@[csimp] theorem labels_csimp : @instLabelsOfHost = @labelsFast := by funext h; exact labels_eq

@[csimp] theorem placed_csimp : @placedB = @placedFast := by funext h F; exact placedFast_eq F

/-- The table's labels are the host's. -/
theorem FHost.labels_eq (f : FHost) : labelsOf f.tab = @instLabelsOfHost f.host := by
  rw [f.tab_eq]; exact (@RealRun.labels_eq f.host).symm

end

end ProverX64V3Clmul.Runtime.RealRun
