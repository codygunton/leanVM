import ProverAsm.Wave0.Cert.ElfCert

/-!
# The relocations by address (the image alone)

The checker filters all 1,681 relocations for each word of a table. `RTree.hit` finds the ones that touch a range in a tree
with bounds, and `hit_eq` says that this is the same filter. `relroG` is `relroOk` over any two such searches.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

/-- Relocations in the list's order, with bounds of their offsets. -/
inductive RTree where
  | leaf (lo hi : Nat) (rs : List Rela)
  | node (lo hi : Nat) (l r : RTree)

namespace RTree

def list : RTree → List Rela
  | leaf _ _ rs => rs
  | node _ _ l r => l.list ++ r.list

def inB (lo hi : Nat) (r : Rela) : Bool := Nat.ble lo r.offset && Nat.ble r.offset hi

def wf : RTree → Bool
  | leaf lo hi rs => rs.all (inB lo hi)
  | node lo hi l r => l.list.all (inB lo hi) && r.list.all (inB lo hi) && l.wf && r.wf

/-- The relocations that touch the `k` bytes from `a`. -/
def hit (a k : Nat) : RTree → List Rela
  | leaf lo hi rs => bif Nat.ble (hi + 8) a || Nat.ble (a + k) lo then [] else rs.filter fun r => hits a k r.offset
  | node lo hi l r => bif Nat.ble (hi + 8) a || Nat.ble (a + k) lo then [] else l.hit a k ++ r.hit a k

theorem out_nil {lo hi a k : Nat} {rs : List Rela} (h : rs.all (inB lo hi) = true)
    (ho : (Nat.ble (hi + 8) a || Nat.ble (a + k) lo) = true) : rs.filter (fun r => hits a k r.offset) = [] := by
  rw [List.filter_eq_nil_iff]
  intro r hr
  have hb := List.all_eq_true.mp h r hr
  simp only [inB, Bool.and_eq_true, Nat.ble_eq] at hb
  simp only [Bool.or_eq_true, Nat.ble_eq] at ho
  simp only [hits, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Nat.ble_eq]
  omega

theorem hit_eq {a k : Nat} : ∀ {t : RTree}, t.wf = true → t.hit a k = t.list.filter fun r => hits a k r.offset
  | leaf lo hi rs, h => by
    unfold hit
    cases ho : (Nat.ble (hi + 8) a || Nat.ble (a + k) lo) with
    | false => rfl
    | true => exact (out_nil h ho).symm
  | node lo hi l r, h => by
    simp only [wf, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    unfold hit list
    rw [List.filter_append]
    cases ho : (Nat.ble (hi + 8) a || Nat.ble (a + k) lo) with
    | false => rw [Bool.cond_false, hit_eq h3, hit_eq h4]
    | true => rw [Bool.cond_true, out_nil h1 ho, out_nil h2 ho]; rfl

end RTree

/-! ## The searches, by the tree -/

/-- `freeOf` by the tree. -/
def freeR (T : RTree) (B a k : Nat) : Bool := Nat.ble (a + k) B || (T.hit a k).isEmpty

/-- `relAt` by the tree. -/
def atR (T : RTree) (a : Nat) : Option Nat :=
  match T.hit a 8 with
  | [r] => if Nat.beq r.offset a && r.rType == R_X86_64_RELATIVE && r.symIdx == 0 && !decide (r.addend < 0) then
      some r.addend.toBitVec.toNat else none
  | _ => none

theorem freeR_eq {T : RTree} (h : T.wf = true) (B : Nat) : freeR T B = freeOf T.list B := by
  funext a k
  unfold freeR freeOf
  rw [RTree.hit_eq h]
  congr 1
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.filter_eq_nil_iff, List.all_eq_true]
  simp only [Bool.not_eq_true', Bool.not_eq_true]

theorem atR_eq {T : RTree} (h : T.wf = true) : atR T = relAt T.list := by
  funext a
  unfold atR relAt
  rw [RTree.hit_eq h]
  generalize T.list.filter _ = l
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- `slotOk` over a search. -/
def slotG (rat : Nat → Option Nat) (elf : File) (n a v : Nat) : Bool :=
  match placeOf elf.phdrs n a 8 with
  | none => false
  | some (_, f) => offDynamic elf.phdrs a 8 && ((f &&& PF_W) == 0 || elf.inRelro a 8) &&
      (match rat a with
        | some w => Nat.beq w v
        | none => false)

/-- `itemOk` over two searches. -/
def itemG (free : Nat → Nat → Bool) (rat : Nat → Option Nat) (elf : File) (t : NatTree) (n : Nat)
    (lk xt : Label → Option Nat) (ae : Label → Bool) (va off : Nat) : RelroItem → Bool
  | .bytes bs => free off bs.length &&
      (match placeOf elf.phdrs n off bs.length with
        | some (o, _) => bytesOk t o bs
        | none => false)
  | .sym l =>
    match rat off with
    | none => false
    | some v => slotG rat elf n off v &&
        (match lk l with
          | some a => Nat.beq v a
          | none => ae l && (match xt l with
              | some a => Nat.beq v a
              | none => true))
  | .rel32 l =>
    match lk l with
    | none => false
    | some a => free off 4 &&
        (match placeOf elf.phdrs n off 4 with
          | some (o, _) => bytesOk t o (le32Bytes (BitVec.ofInt 32 ((a : Int) - va)))
          | none => false)

/-- `relroOk` over two searches. -/
def relroG (free : Nat → Nat → Bool) (rat : Nat → Option Nat) (elf : File) (t : NatTree) (n : Nat)
    (lk xt : Label → Option Nat) (ae : Label → Bool) (va : Nat) (items : List RelroItem) : Bool :=
  match placeOf elf.phdrs n va (sizeOf items) with
  | none => false
  | some (_, f) => (f &&& PF_R) != 0 && (f &&& PF_X) == 0 && ((f &&& PF_W) == 0 || elf.inRelro va (sizeOf items)) &&
      itemsOk (itemG free rat elf t n lk xt ae va) va items

theorem slotG_eq (elf : File) (n a v : Nat) : slotG (relAt elf.relas) elf n a v = slotOk elf n a v := rfl

theorem itemG_eq (elf : File) (t : NatTree) (n B : Nat) (lk xt : Label → Option Nat) (ae : Label → Bool) (va off : Nat)
    (i : RelroItem) : itemG (freeOf elf.relas B) (relAt elf.relas) elf t n lk xt ae va off i =
      itemOk elf t n B lk xt ae va off i := by
  cases i <;> rfl

theorem relroG_eq (elf : File) (t : NatTree) (n B : Nat) (lk xt : Label → Option Nat) (ae : Label → Bool) (va : Nat)
    (items : List RelroItem) : relroG (freeOf elf.relas B) (relAt elf.relas) elf t n lk xt ae va items =
      relroOk elf t n B lk xt ae va items := by
  have h : itemG (freeOf elf.relas B) (relAt elf.relas) elf t n lk xt ae va = itemOk elf t n B lk xt ae va :=
    funext fun off => funext fun i => itemG_eq elf t n B lk xt ae va off i
  unfold relroG relroOk
  rw [h]
  cases placeOf elf.phdrs n va (sizeOf items) <;> rfl

/-! ## The image's tree -/

open Lean Meta Elab Command

def relaE (r : Rela) : Expr := mkApp4 (mkConst ``mkRela) (mkRawNatLit r.offset) (mkRawNatLit r.symIdx.toNat)
  (mkRawNatLit r.rType.toNat) (mkRawNatLit r.addend.toBitVec.toNat)

partial def rtreeE (rs : List Rela) : Expr :=
  let os := rs.map (·.offset)
  let lo := mkRawNatLit (os.foldl min (os.headD 0))
  let hi := mkRawNatLit (os.foldl max 0)
  if rs.length ≤ 8 then
    mkApp3 (mkConst ``RTree.leaf) lo hi (rs.foldr (fun r e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Rela) (relaE r) e)
      (mkApp (mkConst ``List.nil [0]) (mkConst ``Rela)))
  else
    let m := rs.length / 2
    mkApp4 (mkConst ``RTree.node) lo hi (rtreeE (rs.take m)) (rtreeE (rs.drop m))

run_cmd liftTermElabM do
  addDecl (.defnDecl ⟨⟨`Wave0.Cert.rt0, [], mkConst ``RTree⟩, rtreeE rl0, .abbrev, .safe, [`Wave0.Cert.rt0]⟩)

#kernel_true rt_wf : RTree.wf rt0
#kernel_true rt_list : all2 relaEq (RTree.list rt0) rl0

theorem rt0_list : RTree.list rt0 = rl0 := by
  have h := all2_eq (f := id) (fun _ _ => relaEq_eq) rt_list
  rwa [List.map_id] at h

-- closed for the elaborator
attribute [local irreducible] rt0 rl0 imgTree

/-- `relroOk` of the image follows from the search by the tree. -/
theorem relro_of {lk xt : Label → Option Nat} {ae : Label → Bool} {va : Nat} {items : List RelroItem}
    (h : relroG (freeR rt0 B0) (atR rt0) elf0 imgTree imgSize lk xt ae va items = true) :
    relroOk elf0 imgTree imgSize B0 lk xt ae va items = true := by
  rw [freeR_eq rt_wf, atR_eq rt_wf, rt0_list] at h
  exact (relroG_eq elf0 imgTree imgSize B0 lk xt ae va items).symm.trans h

#print axioms relro_of

end Wave0.Cert
