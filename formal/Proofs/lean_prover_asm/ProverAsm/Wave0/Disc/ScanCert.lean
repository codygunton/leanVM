import ProverAsm.Wave0.Disc.Scan
import ProverAsm.Wave0.Cert.FnCmd
import ProverAsm.Wave0.Cert.Data
import ProverAsm.Wave0.Cert.Gen.Elf

/-!
# One function's scan, by the kernel (the image and the function's code alone)

`scanG`: `n` directives of the scan on a reader. `ScanAt`: what `scanX64Func` returns for the function at `va`, its lists
as keys. The command `#scan i code va szs` computes the lists by execution; the kernel checks each piece.
-/

namespace Wave0.Disc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Cert

/-- The size of the instruction `e` at `off`, with what the scan takes from it. -/
noncomputable def stepS (r : Rd) (va off : Nat) (e : Instr) (ds : Program) : Option (Nat × Refs × Refs) :=
  match P.x64RelaxedTlsSize? r off e ds with
  | some len => some (len, [], [])
  | none =>
    match P.decodeX64Instr r off (va + off) with
    | .error _ => none
    | .ok (d, len) => if len == 0 then none else some (len, refsOf (va + off + len) e d)

/-- A directive's size and lists in front of a result. -/
def pushS (len : Nat) (q : Refs × Refs) (x : Option (Nat × List Nat × Refs × Refs)) : Option (Nat × List Nat × Refs × Refs) :=
  x.map fun p => (p.1, len :: p.2.1, q.1 ++ p.2.2.1, q.2 ++ p.2.2.2)

/-- The offset after `n` directives, their sizes, the slot operands and the table references, in order. -/
noncomputable def scanG (r : Rd) (va : Nat) : Nat → Nat → Program → Option (Nat × List Nat × Refs × Refs)
  | 0, off, _ => some (off, [], [], [])
  | n + 1, off, .label _ :: ds => scanG r va n off ds
  | n + 1, off, .align al (some 0x90) :: ds =>
    if al == 0 then none else
    if padG va off al == 0 || !P.checkNopPadding r off (padG va off al) then none else
      pushS (padG va off al) ([], []) (force (off + padG va off al) fun o => scanG r va n o ds)
  | n + 1, off, .instr e :: ds =>
    match stepS r va off e ds with
    | none => none
    | some (len, q) => pushS len q (force (off + len) fun o => scanG r va n o ds)
  | _ + 1, _, _ => none

theorem pushS_eq {len : Nat} {q : Refs × Refs} {x : Option (Nat × List Nat × Refs × Refs)} {o : Nat} {ss : List Nat}
    {G R : Refs} (h : pushS len q x = some (o, ss, G, R)) :
    ∃ ss' G' R', ss = len :: ss' ∧ G = q.1 ++ G' ∧ R = q.2 ++ R' ∧ x = some (o, ss', G', R') := by
  obtain ⟨⟨o', s', g', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  cases h2
  exact ⟨s', g', r', rfl, rfl, rfl, h1⟩

section
variable {elf : File} {va : Nat} {s : ByteArray} {r : Rd}

/-- `off`, sizes and lists after some directives of the scan of `prog`. -/
def Goes (elf : File) (va : Nat) (s : ByteArray) (off : Nat) (ds : Program) (o : Nat) (ds' : Program) (ss : List Nat)
    (G R : Refs) : Prop := ∀ z c g t, ∃ c', scanX64Func.go elf va s off z c g t ds =
      scanX64Func.go elf va s o (ss.reverse ++ z) c' (gotOf G.reverse ++ g) (R.reverse ++ t) ds'

theorem gotOf_append (a b : Refs) : gotOf (a ++ b) = gotOf a ++ gotOf b := by unfold gotOf; rw [List.filterMap_append]

theorem Goes.trans {off o o' : Nat} {ds ds' ds'' : Program} {ss ss' : List Nat} {G R G' R' : Refs}
    (h : Goes elf va s off ds o ds' ss G R) (h' : Goes elf va s o ds' o' ds'' ss' G' R') :
    Goes elf va s off ds o' ds'' (ss ++ ss') (G ++ G') (R ++ R') := by
  intro z c g t
  obtain ⟨c1, h1⟩ := h z c g t
  obtain ⟨c2, h2⟩ := h' (ss.reverse ++ z) c1 (gotOf G.reverse ++ g) (R.reverse ++ t)
  refine ⟨c2, ?_⟩
  rw [h1, h2, List.reverse_append, List.reverse_append, List.reverse_append, gotOf_append]
  simp only [List.append_assoc]

theorem scanG_goes (hr : Rd.of s = r) : ∀ {n off : Nat} {ds : Program} {o : Nat} {ss : List Nat} {G R : Refs},
    scanG r va n off ds = some (o, ss, G, R) → Goes elf va s off ds o (ds.drop n) ss G R := by
  intro n
  induction n with
  | zero =>
    intro off ds o ss G R h
    simp only [scanG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact fun z c g t => ⟨c, rfl⟩
  | succ n ih =>
    intro off ds o ss G R h
    unfold scanG at h
    simp only [force_eq] at h
    split at h
    · cases ‹_ + 1 = 0›
    · rename_i n' off' l ds' hn
      cases hn
      exact fun z c g t => ih h z c g t
    · rename_i n' off' al ds' hn
      cases hn
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i h1 h2
          obtain ⟨ss', G', R', rfl, rfl, rfl, h3⟩ := pushS_eq h
          refine Goes.trans (ss := [padG va _ al]) (G := []) (R := []) (fun z c g t => ⟨c, ?_⟩) (ih h3)
          rw [← hr, ← P.checkNopPadding_eq] at h2
          rw [scanX64Func.go]
          unfold padG at h2 ⊢
          simp only [h1, h2, Bool.false_eq_true, ite_false]
          rfl
    · rename_i n' off' e ds' hn
      cases hn
      split at h
      · cases h
      · rename_i len q hl
        obtain ⟨ss', G', R', rfl, rfl, rfl, h3⟩ := pushS_eq h
        refine Goes.trans (ss := [len]) (fun z c g t => ?_) (ih h3)
        unfold stepS at hl
        split at hl
        · rename_i len' h1
          cases hl
          rw [← hr, ← P.x64RelaxedTlsSize?_eq] at h1
          refine ⟨c, ?_⟩
          rw [scanX64Func.go, h1]
          rfl
        · rename_i h1
          rw [← hr, ← P.x64RelaxedTlsSize?_eq] at h1
          split at hl
          · cases hl
          · rename_i d len' h2
            rw [← hr, ← P.decodeX64Instr_eq] at h2
            split at hl
            · cases hl
            · rename_i h4
              cases hl
              exact go_instr h1 h2 (Bool.eq_false_iff.mpr h4)
    · cases h

end

/-- The keys and addresses of `l` are `k`. -/
def keysEq : Refs → List (Nat × Nat) → Bool
  | [], [] => true
  | p :: l, q :: k => Nat.beq (labelKey p.1) q.1 && Nat.beq p.2 q.2 && keysEq l k
  | _, _ => false

theorem keysEq_eq : ∀ {l : Refs} {k : List (Nat × Nat)}, keysEq l k = true → l.map byKey = k
  | [], [], _ => rfl
  | p :: l, q :: k, h => by
    simp only [keysEq, Bool.and_eq_true] at h
    rw [List.map_cons, keysEq_eq h.2]
    exact congrArg (· :: k) (Prod.ext (Nat.eq_of_beq_eq_true h.1.1) (Nat.eq_of_beq_eq_true h.1.2))
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- One certificate: `n` directives from the directive `i` at `off` end at `o`, with these sizes and lists. -/
noncomputable def pieceS (r : Rd) (va : Nat) (prog : Program) (i n off o : Nat) (szs : List Nat) (g t : List (Nat × Nat)) : Bool :=
  match scanG r va n off (prog.drop i) with
  | some p => Nat.beq p.1 o && natsEq p.2.1 szs && keysEq p.2.2.1 g && keysEq p.2.2.2 t
  | none => false

/-- The scan of `prog` has passed `i` directives. -/
def Scanned (elf : File) (va : Nat) (s : ByteArray) (prog : Program) (i off : Nat) (ss : List Nat) (g t : List (Nat × Nat)) :
    Prop := ∃ G R : Refs, G.map byKey = g ∧ R.map byKey = t ∧ Goes elf va s 0 prog off (prog.drop i) ss G R

section
variable {elf : File} {va : Nat} {s : ByteArray} {r : Rd} {prog : Program}

theorem Scanned.zero : Scanned elf va s prog 0 0 [] [] [] := ⟨[], [], rfl, rfl, fun _ c _ _ => ⟨c, rfl⟩⟩

theorem Scanned.step (hr : Rd.of s = r) {i off n o j : Nat} {ss szs : List Nat} {g t g' t' : List (Nat × Nat)}
    (h : Scanned elf va s prog i off ss g t) (hp : pieceS r va prog i n off o szs g' t' = true) (hj : i + n = j) :
    Scanned elf va s prog j o (ss ++ szs) (g ++ g') (t ++ t') := by
  subst hj
  obtain ⟨G, R, rfl, rfl, h⟩ := h
  unfold pieceS at hp
  split at hp
  · rename_i p e
    obtain ⟨o', s', G', R'⟩ := p
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
    obtain rfl := Nat.eq_of_beq_eq_true h1
    obtain rfl := natsEq_eq h2
    refine ⟨G ++ G', R ++ R', by rw [List.map_append, keysEq_eq h3], by rw [List.map_append, keysEq_eq h4], ?_⟩
    have := h.trans (scanG_goes (elf := elf) hr e)
    rwa [List.drop_drop] at this
  · cases hp

/-- What the trusted scan returns, its lists on keys. -/
def ScanAt (elf : File) (va : Nat) (prog : Program) (szs : List Nat) (g t : List (Nat × Nat)) : Prop :=
  ∃ (c : List (String × Nat)) (G R : Refs), scanX64Func elf va prog = .ok (szs, c, gotOf G.reverse, R.reverse) ∧ G.map byKey = g ∧ R.map byKey = t

/-- The bytes that the scan of `len` directives at `va` reads: the segment maps the file's offset `va` there. -/
def capOk (ph : List Phdr) (n va len cap : Nat) : Bool :=
  match segOf ph n va 1 with
  | some p => Nat.beq p.pOffset p.pVaddr && Nat.ble p.pVaddr va && Nat.ble (va + cap) n &&
      Nat.beq cap (min (min (p.pVaddr + p.pFilesz - va) (n - va)) (len * 16 + 64))
  | none => false

theorem Scanned.done {t : NatTree} {n B : Nat} (h : Img elf t n B) {i off len cap : Nat} {ss szs : List Nat}
    {g k : List (Nat × Nat)} (hs : ∀ s, Rd.of s = win t va cap → Scanned elf va s prog i off ss g k)
    (hi : Nat.beq prog.length len = true) (hle : Nat.ble len i = true) (hc : capOk elf.phdrs n va len cap = true)
    (hz : natsEq ss szs = true) : ScanAt elf va prog szs g k := by
  obtain rfl := natsEq_eq hz
  have hi := Nat.eq_of_beq_eq_true hi
  have hle := Nat.le_of_ble_eq_true hle
  unfold capOk at hc
  split at hc
  swap
  · cases hc
  rename_i p hp
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.eq_of_beq_eq_true h4
  have hb : sliceBytes elf.bytes va cap = some ((img t n).extract va (va + cap)) := by
    rw [h.bytes]
    unfold sliceBytes
    exact ite_eq_left (by rw [img_size]; exact h3)
  have hrd : Rd.of ((img t n).extract va (va + cap)) = win t va cap := slice_rd (n := n) (by rw [h.bytes] at hb; exact hb)
  obtain ⟨G, R, hG, hR, hg⟩ := hs _ hrd
  obtain ⟨c, hg⟩ := hg [] [] [] []
  refine ⟨c, G, R, ?_, hG, hR⟩
  have hsz : elf.bytes.size = n := by rw [h.bytes, img_size]
  have hoff : p.pOffset + (va - p.pVaddr) = va := by omega
  unfold scanX64Func
  rw [seg_eq h, hp]
  dsimp only
  rw [hoff, hsz, hi, ← h4, hb]
  dsimp only
  rw [hg, List.drop_eq_nil_of_le (by omega), scanX64Func.go]
  simp only [List.append_nil, List.reverse_reverse]
  rfl

end

/-! ## The command -/

open Lean Meta Elab Command

/-- What the scan of the directives gives, by execution: for each piece the lists. -/
def runScan (bs : ByteArray) (va : Nat) : Nat → Nat → Program → Refs → Refs → List (Refs × Refs) → Except String (List (Refs × Refs))
  | _, _, [], g, t, acc => .ok ((g.reverse, t.reverse) :: acc).reverse
  | k, off, d :: ds, g, t, acc => do
    let (k, g, t, acc) := if k == pieceDirs then (0, [], [], (g.reverse, t.reverse) :: acc) else (k, g, t, acc)
    match d with
    | .label _ => runScan bs va (k + 1) off ds g t acc
    | .align al _ => runScan bs va (k + 1) (off + padG va off al) ds g t acc
    | .instr e =>
      match x64RelaxedTlsSize? bs off e ds with
      | some len => runScan bs va (k + 1) (off + len) ds g t acc
      | none => do
        let (d, len) ← decodeX64Instr bs off (va + off)
        let q := refsOf (va + off + len) e d
        runScan bs va (k + 1) (off + len) ds (q.1.reverse ++ g) (q.2.reverse ++ t) acc
    | _ => .error "directive"

elab "#scan " i:num c:ident va:num szs:ident : command => do
  let nm := fun (s : String) => Name.mkSimple s!"{s}_{i.getNat}"
  let mk := fun (s : String) => mkIdent (`ScG ++ nm s)
  let q (k : Nat) : TSyntax `term := quote k
  let t0 ← IO.monoMsNow
  let prog ← liftTermElabM (do evalProg (← realizeGlobalConstNoOverload c))
  let sizes ← liftTermElabM (do evalNats (← realizeGlobalConstNoOverload szs))
  let a := va.getNat
  let len := prog.length
  let some p := segOf ph0 imgSize a 1 | throwError "segment"
  let cap := min (min (p.pVaddr + p.pFilesz - a) (imgSize - a)) (len * 16 + 64)
  let bs : ByteArray := ⟨(Array.range cap).map fun k => imgByte imgTree (a + k)⟩
  let parts ← match runScan bs a 0 0 prog [] [] [] with
    | .ok x => pure x
    | .error e => throwError e
  let mut d : Nat := 0
  let mut off : Nat := 0
  let mut done : Nat := 0
  let mut k : Nat := 0
  let mut ker : Nat := 0
  let mut run ← `(Scanned.zero)
  let mut szAll ← `(([] : List Nat))
  let mut gAll ← `(([] : List (Nat × Nat)))
  let mut tAll ← `(([] : List (Nat × Nat)))
  for (g, t) in parts do
    let ds := (prog.drop d).take pieceDirs
    let used := (ds.filter fun | .label _ => false | _ => true).length
    let o := off + ((sizes.drop done).take used).sum
    let gn := `ScG ++ Name.mkSimple s!"g_{i.getNat}_{k}"
    let tn := `ScG ++ Name.mkSimple s!"t_{i.getNat}_{k}"
    let dec : Name → Refs → TermElabM Unit := fun n l => addDecl (.defnDecl (mkDefinitionValEx (`Wave0.Disc ++ n) []
      (mkApp (mkConst ``List [0]) natPairT) (pairsE (l.map byKey)) .abbrev .safe [`Wave0.Disc ++ n]))
    liftTermElabM (dec gn g)
    liftTermElabM (dec tn t)
    let sz ← `(List.take $(q used) (List.drop $(q done) $szs))
    let pn := `ScG ++ Name.mkSimple s!"p_{i.getNat}_{k}"
    ker := ker + (← liftTermElabM do
      let e ← elabBool (← `(pieceS (win imgTree $(q a) $(q cap)) $(q a) $c $(q d) $(q ds.length) $(q off) $(q o) $sz
        $(mkIdent gn) $(mkIdent tn)))
      kernelRefl (`Wave0.Disc ++ pn) (← mkEq e (mkConst ``true)))
    run ← `(Scanned.step hr $run $(mkIdent pn) (rfl : $(q d) + $(q ds.length) = $(q (d + ds.length))))
    szAll ← `($szAll ++ $sz)
    gAll ← `($gAll ++ $(mkIdent gn))
    tAll ← `($tAll ++ $(mkIdent tn))
    d := d + ds.length
    off := o
    done := done + used
    k := k + 1
  liftTermElabM do
    let _ ← kernelRefl (`Wave0.Disc.ScG ++ nm "len") (← mkEq (← elabBool (← `(Nat.beq (List.length $c) $(q len)))) (mkConst ``true))
    let _ ← kernelRefl (`Wave0.Disc.ScG ++ nm "cap") (← mkEq (← elabBool (← `(capOk ph0 imgSize $(q a) $(q len) $(q cap)))) (mkConst ``true))
    let _ ← kernelRefl (`Wave0.Disc.ScG ++ nm "szs") (← mkEq (← elabBool (← `(natsEq $szAll $szs))) (mkConst ``true))
  elabCommand (← `(noncomputable abbrev $(mk "kl") : List (Nat × Nat) × List (Nat × Nat) := ($gAll, $tAll)))
  elabCommand (← `(theorem $(mk "sc") {elf : NativeRustc.Binary.Elf64.File} {B : Nat} (h : Img elf imgTree imgSize B)
      (hph : elf.phdrs = ph0) : ScanAt elf $(q a) $c $szs $(mk "kl").1 $(mk "kl").2 :=
    Scanned.done h (cap := $(q cap)) (i := $(q d)) (fun s hr => $run) $(mk "len") rfl (by rw [hph]; exact $(mk "cap")) $(mk "szs")))
  logInfo m!"scan {i.getNat}: {d} directives in {k} pieces, kernel {ker} ms, all {(← IO.monoMsNow) - t0} ms"

end Wave0.Disc
