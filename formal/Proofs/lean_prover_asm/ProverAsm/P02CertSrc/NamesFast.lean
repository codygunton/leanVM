module

public import ProverAsm.Runtime.X64.FileFast
public import ProverAsm.P02CertSrc.LoadedNames
import all ProverAsm.Runtime.X64.StructFast
import ProverAsm.Heavy

/-!
# `namesOk` with search trees

`namesOk` searches `.symtab` and the relocations by string for each label. Here a label is its number, and no string is read:

- the tree `A` of all labels has each label's number and address, so one walk of `A` is the test of each label (`allT`);
- `M` is `.symtab` as a tree: the number of the name and the index in one key, the symbol's numbers in the value (`symRows`). `M.vals` finds
  all symbols of one name (`vals_perm`), so a name that occurs twice is seen;
- `imps`: the imports that the loader binds (`impRows`).

`NameTab f C N` says that these stand for the parsed file: a statement on the parser's result, proved once for a file. `namesOk_of_fast`:
the tests give `namesOk`. The labels in the operands (`hrefs`) go with the code's certificate, one function at a time (`refs_of`).
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Kraken.X64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-! ## The symbols -/

/-- The least key that may come next in a walk of a search tree. -/
def KTree.sorted : KTree → Nat → Option Nat
  | .tip, b => some b
  | .node k _ _ l r, b =>
    match l.sorted b with
    | some b' => bif Nat.ble b' k then r.sorted (k + 1) else none
    | none => none

/-- The values of the keys from `lo` to below `hi`. -/
def KTree.vals (lo hi : Nat) : KTree → List Nat
  | .tip => []
  | .node k _ a l r =>
    (bif Nat.blt lo k then l.vals lo hi else []) ++ ((bif Nat.ble lo k && Nat.blt k hi then [a] else []) ++
      bif Nat.blt k hi then r.vals lo hi else [])

/-- The numbers of a symbol in one. -/
def packS (s : NativeRustc.Binary.Elf64.Sym) : Nat := s.info.toNat + 256 * (s.shndx.toNat + 65536 * (s.size + 2 ^ 64 * s.value))

def infoOf (v : Nat) : Nat := v % 256
def shndxOf (v : Nat) : Nat := v / 256 % 65536
def sizeOf' (v : Nat) : Nat := v / 16777216 % 2 ^ 64
def valueOf (v : Nat) : Nat := v / 16777216 / 2 ^ 64

/-- Each symbol's row: the number of its name and its index `i`, and its numbers. -/
def symRows : Nat → List NativeRustc.Binary.Elf64.Sym → List (Nat × Nat)
  | _, [] => []
  | i, s :: ss => (labelKey s.name * 65536 + i, packS s) :: symRows (i + 1) ss

/-- A relocation that binds an import: the number of the name, the symbol's section, the slot, the addend. -/
structure Imp where
  key : Nat
  shndx : Nat
  slot : Nat
  add : Nat

def impRow (f : File) (r : Rela) : Option Imp :=
  if r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT then
    (f.dynsym[r.symIdx.toNat]?).map fun s ↦ ⟨labelKey s.name, s.shndx.toNat, r.offset, r.addend.toBitVec.toNat⟩
  else none

def impRows (f : File) : List Imp := f.relas.filterMap (impRow f)

structure Names where
  M : KTree
  imps : List Imp
  /-- The size of `PT_TLS`, and of the thread's block. -/
  tlsLen : Nat
  tlsBlk : Nat

/-- **The names stand for the parsed file.** -/
structure NameTab (f : File) (C : Ctx) (N : Names) : Prop extends FileTab f C where
  syms : isTab N.M (symRows 0 f.symtab) = true
  sorted : (N.M.sorted 0).isSome = true
  few : f.symtab.length ≤ 65536
  sizes : ∀ s ∈ f.symtab, s.size < 2 ^ 64
  imps : impRows f = N.imps
  loader : f.runsWithoutLoader = false
  tlsSeg : ∃ p, f.phdrs.filter (·.pType == 7) = [p] ∧ p.pMemsz = N.tlsLen
  tls : tlsBlock f = some N.tlsBlk

/-! ## Endings -/

def sTls : Nat := 20537665709224202
def sGot : Nat := 1470605969084856059305
def sPlt : Nat := 1447947060
def sIdx : Nat := 77697028815305

/-- The number of the name before the ending `S`, at most `j` digits. -/
def stemAt (S k j : Nat) : Option Nat :=
  let n := k % 257 ^ j
  bif Nat.beq (k / 257 ^ j) S && okS n && joinK S n k then some n else none

def stem (S k : Nat) : Option Nat :=
  let j := digs k - digs S
  match stemAt S k j with
  | some n => some n
  | none => match stemAt S k (j - 1) with
    | some n => some n
    | none => stemAt S k (j + 1)

/-! ## The tests of a label, by its number -/

/-- All symbols with the name `k`. -/
def symsOf (N : Names) (k : Nat) : List Nat := N.M.vals (k * 65536) ((k + 1) * 65536)

def definedOf (N : Names) (k : Nat) : List Nat := (symsOf N k).filter fun v ↦ !Nat.beq (shndxOf v) 0

def symK (N : Names) (k a : Nat) : Bool :=
  match definedOf N k with
  | [v] => Nat.blt (shndxOf v) 0xFF00 && !Nat.beq (infoOf v % 16) 6 && Nat.beq (valueOf v) a
  | _ => false

def tlsK (N : Names) (k a : Nat) : Bool :=
  match stem sTls k with
  | some n => (match symsOf N n with
    | [v] => Nat.beq (infoOf v % 16) 6 && !Nat.beq (shndxOf v) 0 && Nat.blt (shndxOf v) 0xFF00 &&
        Nat.ble (valueOf v + sizeOf' v) N.tlsLen && Nat.beq ((a + N.tlsBlk) % 2 ^ 64) (valueOf v)
    | _ => false)
  | none => false

def cellK (N : Names) (c : Nat × Nat) : Bool :=
  okS c.1 && match stem sTls c.1 with
    | some n => (match symsOf N n with
      | [v] => Nat.ble c.2 (sizeOf' v)
      | _ => false)
    | none => false

/-- The slot of the import with the number `n`. -/
def slotOf (C : Ctx) (N : Names) (n : Nat) : Option Nat :=
  match N.imps.filter fun i ↦ Nat.beq i.key n with
  | [i] => bif Nat.beq i.shndx 0 && Nat.beq i.add 0 && Nat.beq (C.rels.hit i.slot 8).length 1 && relroK C.frm i.slot 8 &&
      !dynK C.frm i.slot 8 then some i.slot else none
  | _ => none

def gotK (C : Ctx) (N : Names) (k a : Nat) : Bool :=
  match stem sGot k with
  | some n => (match slotOf C N n with
    | some v => Nat.beq v a
    | none => false)
  | none => false

/-- The `k` bytes from `a` are executable and not writable. -/
def execK (C : Ctx) (a k : Nat) : Bool :=
  match C.frm.segs.find? fun s ↦ Nat.ble s.lo a && Nat.ble (a + k) s.hi with
  | some s => s.ex && s.ro && Nat.ble (s.off + (a - s.lo) + k) C.n
  | none => false

def viaK (C : Ctx) (a v : Nat) : Bool :=
  execK C a 6 && match placeK C a 6 with
    | some o => Nat.beq (byteN C.t o) 0xFF && Nat.beq (byteN C.t (o + 1)) 0x25 &&
        BitVec.ofNat 64 (a + 6) + (BitVec.ofNat 32 (wordN C.t (o + 2))).signExtend 64 == BitVec.ofNat 64 v
    | none => false

def pltK (C : Ctx) (N : Names) (k a : Nat) : Bool :=
  match stem sPlt k with
  | some n => (match slotOf C N n with
    | some v => viaK C a v
    | none => false)
  | none => false

/-- The numbers of `relaxedTls`. -/
def relaxedK : List Nat :=
  [99004781112685492878705870410564192085728715211994139730441316633122016320252672714619610289552443194634266520147990740340897010794535338392132102149861912156044908621679795403811729495,
    6539166787711764119145644034747354323070295911037000935055918522301076055936368780127909479451955934925888230630056455536601385221752075433958437888627089288749990430158083380243833746124792,
    608675065610231698201417350909432861113043970687881616308127050922084086365161477361573676324584853849538639443086463843561247133225590997482162830502579079174894962577827799811980422722712031974130639459849668198855360974020671901,
    3337714902983888245429834859266669709716829414376163570579504053850174716296610825975251434156995433984373699258695762689221941735255768497679119804098743507298035995587067793109353657776481161242765685440461091331932980868688182656524750790687405368041616224164437,
    3337714902983888245429834859266669709716829414376163570579504053850174716296610825975251353576489245506034080870826265568837007521089795951630875972983888088590066880415401510906064447531186792765317071649055082412355212563037093100279331935713247233171537141693955,
    14560682471243799050579478095868847174482930411782177456587560852180897288522536770973104643490858056690541109920452977534178949881386042945002800537552487347314699216474477861134311116051626254921384530818657981101904406111061527152776885384747545379708872076087066201019494,
    948696841423210873448157981663822645131357311675579143975338578624735609202947023464123148057711032727946530598148944125861740015297,
    948696841423210112341653738329792437521199050568448916785531115120929917147766982129614564183452549199785707221533040977434563540455,
    25444228745960180673670615969006806841539944914625452212087618364724325204760588438791033740513956570688475336508317453692184280290267112752002969756727674329227541619597722182522935090118]

def idxK (C : Ctx) (k a : Nat) : Bool :=
  relaxedK.any (Nat.beq k) && Nat.beq a 0 && match placeK C 0 16 with
    | some o => bytesK C.t (o + 8) (List.replicate 8 0)
    | none => false

def plainK (N : Names) (k a : Nat) : Bool :=
  noEnd sTls k && noEnd sGot k && noEnd sPlt k && noEnd sIdx k && (dotL k || symK N k a)

/-- **The binding of the label with the number `k` at `a`.** -/
def bindK (C : Ctx) (N : Names) (k a : Nat) : Bool :=
  Nat.blt a (2 ^ 64) && (tlsK N k a || idxK C k a || !Nat.beq a 0 && (plainK N k a || gotK C N k a || pltK C N k a))

/-- The test of each entry of the tree with an index below `n`. -/
def allT (p : Nat → Nat → Bool) (n : Nat) : KTree → Bool
  | .tip => true
  | .node k i a l r => (bif Nat.blt i n then p k a else true) && allT p n l && allT p n r

/-- A digit of `k` is `d`, in the first `n`. -/
def hasDig (d : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, k => bif Nat.beq k 0 then false else Nat.beq (k % 257) d || hasDig d n (k / 257)

/-- A label of the library: no `@`, not in the prover's part, not defined by `.symtab`. -/
def libK (A : KTree) (n : Nat) (N : Names) (k : Nat) : Bool :=
  okS k && (look A n k).isNone && !hasDig 65 4096 k && (definedOf N k).isEmpty

end

public section

/-! ## The symbols of a name -/

namespace KTree

private theorem sorted_spec : ∀ {T : KTree} {b b' : Nat}, T.sorted b = some b' →
    b ≤ b' ∧ ∀ x ∈ T.entries, b ≤ x.1 ∧ x.1 < b'
  | .tip, b, b', h => by
    obtain rfl := Option.some.inj h
    exact ⟨Nat.le_refl _, by simp [entries]⟩
  | .node k i a l r, b, b', h => by
    unfold sorted at h
    split at h
    · next c hl =>
      cases hc : Nat.ble c k with
      | false =>
        rw [hc] at h
        cases h
      | true =>
        rw [hc] at h
        have hc := Nat.le_of_ble_eq_true hc
        obtain ⟨l1, l2⟩ := sorted_spec hl
        obtain ⟨r1, r2⟩ := sorted_spec h
        refine ⟨by omega, fun x hx ↦ ?_⟩
        unfold entries at hx
        rcases List.mem_append.mp hx with hx | hx
        · have := l2 x hx
          omega
        · rcases List.mem_cons.mp hx with rfl | hx
          · dsimp only
            omega
          · have := r2 x hx
            omega
    · cases h

abbrev inR (lo hi : Nat) (x : Nat × Nat × Nat) : Bool := Nat.ble lo x.1 && Nat.blt x.1 hi

private theorem none_of {lo hi : Nat} {xs : List (Nat × Nat × Nat)} (h : ∀ x ∈ xs, x.1 < lo ∨ hi ≤ x.1) :
    xs.filter (inR lo hi) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  have := h x hx
  simp only [inR, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  omega

/-- **The pruned walk finds each entry of the range.** -/
theorem vals_eq {lo hi : Nat} : ∀ {T : KTree} {b : Nat}, (T.sorted b).isSome = true →
    T.vals lo hi = (T.entries.filter (inR lo hi)).map (·.2.2)
  | .tip, _, _ => rfl
  | .node k i a l r, b, h => by
    obtain ⟨b', h⟩ := Option.isSome_iff_exists.mp h
    unfold sorted at h
    split at h
    · next c hl =>
      cases hc : Nat.ble c k with
      | false =>
        rw [hc] at h
        cases h
      | true =>
        rw [hc] at h
        have h : r.sorted (k + 1) = some b' := h
        have hc := Nat.le_of_ble_eq_true hc
        have hl2 := (sorted_spec hl).2
        have hr2 := (sorted_spec h).2
        have el : (bif Nat.blt lo k then l.vals lo hi else []) = (l.entries.filter (inR lo hi)).map (·.2.2) := by
          cases e : Nat.blt lo k with
          | true => exact vals_eq (b := b) (by rw [hl]; rfl)
          | false =>
            rw [none_of fun x hx ↦ ?_]
            · rfl
            · have := hl2 x hx
              have := mt Nat.blt_eq.mpr (Bool.eq_false_iff.mp e)
              omega
        have er : (bif Nat.blt k hi then r.vals lo hi else []) = (r.entries.filter (inR lo hi)).map (·.2.2) := by
          cases e : Nat.blt k hi with
          | true => exact vals_eq (b := k + 1) (by rw [h]; rfl)
          | false =>
            rw [none_of fun x hx ↦ ?_]
            · rfl
            · have := hr2 x hx
              have := mt Nat.blt_eq.mpr (Bool.eq_false_iff.mp e)
              omega
        unfold vals entries
        rw [el, er, List.filter_append, List.map_append, List.filter_cons]
        cases e : Nat.ble lo k && Nat.blt k hi with
        | true =>
          rw [show inR lo hi (k, i, a) = true from e]
          rfl
        | false =>
          rw [show inR lo hi (k, i, a) = false from e]
          rfl
    · cases h

end KTree

/-- **The tree's entries are the list's**, in another order. -/
theorem isTab_perm {T : KTree} {es : List (Nat × Nat)} (h : isTab T es = true) :
    es.Perm (T.entries.map fun x ↦ (x.1, x.2.2)) := by
  have hn : es.Nodup := List.Pairwise.of_map (·.1) (fun _ _ hk he ↦ hk (congrArg (·.1) he)) (isTab_nodup h)
  refine (List.Nodup.subperm hn fun x hx ↦ ?_).perm_of_length_le ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact List.mem_map.mpr ⟨_, isTab_mem h hj, rfl⟩
  · rw [List.length_map, KTree.length_entries, Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2]

abbrev inP (k : Nat) (x : Nat × Nat) : Bool := Nat.ble (k * 65536) x.1 && Nat.blt x.1 ((k + 1) * 65536)

private theorem symRows_filter (k : Nat) : ∀ {ss : List NativeRustc.Binary.Elf64.Sym} {i : Nat}, i + ss.length ≤ 65536 →
    ((symRows i ss).filter (inP k)).map (·.2) = (ss.filter fun s ↦ Nat.beq (labelKey s.name) k).map packS
  | [], _, _ => rfl
  | s :: ss, i, h => by
    rw [List.length_cons] at h
    have ih := symRows_filter k (ss := ss) (i := i + 1) (by omega)
    have e : inP k (labelKey s.name * 65536 + i, packS s) = Nat.beq (labelKey s.name) k := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq]
      dsimp only
      omega
    rw [symRows, List.filter_cons, List.filter_cons, e]
    cases Nat.beq (labelKey s.name) k with
    | true => simpa using ih
    | false => simpa using ih

variable {f : File} {C : Ctx} {N : Names}

/-- **All symbols of the name with the number `k`.** -/
theorem vals_perm (h : NameTab f C N) (k : Nat) :
    ((f.symtab.filter fun s ↦ Nat.beq (labelKey s.name) k).map packS).Perm (symsOf N k) := by
  rw [← symRows_filter k (i := 0) (by have := h.few; omega)]
  unfold symsOf
  rw [KTree.vals_eq h.sorted]
  have := ((isTab_perm h.syms).filter (inP k)).map (·.2)
  rwa [List.filter_map, List.map_map] at this

private theorem one_of {ss : List NativeRustc.Binary.Elf64.Sym} {v : Nat} (h : (ss.map packS).Perm [v]) : ∃ s, ss = [s] ∧ packS s = v := by
  have := List.perm_singleton.mp h
  match ss, this with
  | [s], h => exact ⟨s, rfl, (List.cons.inj h).1⟩

private theorem info_pack (s : NativeRustc.Binary.Elf64.Sym) : infoOf (packS s) = s.info.toNat := by
  have := s.info.toNat_lt
  unfold infoOf packS
  omega

private theorem shndx_pack (s : NativeRustc.Binary.Elf64.Sym) : shndxOf (packS s) = s.shndx.toNat := by
  have := s.info.toNat_lt
  have := s.shndx.toNat_lt
  unfold shndxOf packS
  omega

private theorem size_pack {s : NativeRustc.Binary.Elf64.Sym} (h : s.size < 2 ^ 64) :
    sizeOf' (packS s) = s.size ∧ valueOf (packS s) = s.value := by
  have := s.info.toNat_lt
  have := s.shndx.toNat_lt
  unfold sizeOf' valueOf packS
  omega

private theorem name_beq (a b : Label) : (a == b) = Nat.beq (labelKey a) (labelKey b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]
  exact ⟨congrArg labelKey, labelKey_inj⟩

private theorem undef_beq (s : NativeRustc.Binary.Elf64.Sym) : (s.shndx != SHN_UNDEF) = !Nat.beq (shndxOf (packS s)) 0 := by
  rw [shndx_pack, Bool.eq_iff_iff, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  exact not_congr (UInt16.toNat_inj (b := SHN_UNDEF)).symm

private theorem defined_perm (h : NameTab f C N) (l : Label) :
    ((f.symtab.filter fun s ↦ s.name == l && s.shndx != SHN_UNDEF).map packS).Perm (definedOf N (labelKey l)) := by
  have := (vals_perm h (labelKey l)).filter fun v ↦ !Nat.beq (shndxOf v) 0
  rw [List.filter_map, List.filter_filter] at this
  unfold definedOf
  refine List.Perm.trans (List.Perm.of_eq (congrArg (List.map packS) (List.filter_congr fun s _ ↦ ?_))) this
  rw [name_beq, undef_beq, Bool.and_comm]
  rfl

private theorem and15 (x : UInt8) : (x &&& 0xF = 6) ↔ x.toNat % 16 = 6 := by
  rw [← UInt8.toNat_inj, UInt8.toNat_and]
  exact Eq.congr_left (Nat.and_two_pow_sub_one_eq_mod x.toNat 4)

theorem symK_ok (h : NameTab f C N) {l : Label} {a : Nat} (hs : symK N (labelKey l) a = true) : symAtAddr f l a = true := by
  unfold symK at hs
  have hp := defined_perm h l
  split at hs
  · next v hv =>
    rw [hv] at hp
    obtain ⟨s, es, rfl⟩ := one_of hp
    have hm : s ∈ f.symtab := (List.mem_filter.mp (es ▸ List.mem_singleton_self s)).1
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq, Nat.beq_eq] at hs
    rw [shndx_pack, info_pack, (size_pack (h.sizes s hm)).2] at hs
    unfold symAtAddr
    rw [es]
    refine decide_eq_true ⟨UInt16.lt_iff_toNat_lt.mpr hs.1.1, fun c ↦ hs.1.2 ((and15 _).mp c), hs.2⟩
  · cases hs

/-! ## Endings -/

theorem sTls_key : labelKey "@DTPOFF" = sTls := by decide +kernel
theorem sGot_key : labelKey "@GOTPCREL" = sGot := by decide +kernel
theorem sPlt_key : labelKey "@PLT" = sPlt := by decide +kernel
theorem sIdx_key : labelKey "@TLSLD" = sIdx := by decide +kernel

private theorem stemAt_ok {S k j n : Nat} (h : stemAt S k j = some n) : okS n = true ∧ joinK S n k = true := by
  unfold stemAt at h
  dsimp only at h
  cases hc : Nat.beq (k / 257 ^ j) S && okS (k % 257 ^ j) && joinK S (k % 257 ^ j) k with
  | false =>
    rw [hc] at h
    cases h
  | true =>
    rw [hc] at h
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.2, hc.2⟩

/-- **The name before an ending.** -/
theorem stem_ok {S k n : Nat} (h : stem S k = some n) {l t : Label} (hl : labelKey l = k) (ht : labelKey t = S) :
    okS n = true ∧ l = strK n ++ t := by
  have key : okS n = true ∧ joinK S n k = true := by
    unfold stem at h
    dsimp only at h
    split at h
    · next e => exact Option.some.inj h ▸ stemAt_ok e
    · split at h
      · next e => exact Option.some.inj h ▸ stemAt_ok e
      · exact stemAt_ok h
  exact ⟨key.1, labelKey_inj (hl.trans (key_join key.2 (key_strK key.1) ht).symm)⟩

private theorem ends_of {l r t : Label} (h : l = r ++ t) : l.endsWith t = true := endsWith_iff.mpr ⟨r, h⟩

private theorem app_beq (n : Label) {r t l : Label} (h : l = r ++ t) : (n ++ t == l) = Nat.beq (labelKey n) (labelKey r) := by
  rw [← name_beq, h, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact String.append_left_inj t

/-- A name with one ending of the four has no other. -/
private theorem no_two {l r t u : Label} (h : l = r ++ t) (hu : l.endsWith u = true) (h1 : u.toList.length ≤ t.toList.length)
    (h2 : (u.toList.isSuffixOf t.toList) = false) : False := by
  obtain ⟨q, hq⟩ := endsWith_iff.mp hu
  have e : r.toList ++ t.toList = q.toList ++ u.toList := by
    rw [← String.toList_append, ← String.toList_append, ← h, hq]
  have : u.toList <:+ t.toList :=
    List.suffix_of_suffix_length_le ⟨q.toList, e.symm⟩ (List.suffix_append _ _) h1
  rw [← List.isSuffixOf_iff_suffix, h2] at this
  cases this

private theorem no_two' {l r t u : Label} (h : l = r ++ t) (hu : l.endsWith u = true) (h1 : t.toList.length ≤ u.toList.length)
    (h2 : (t.toList.isSuffixOf u.toList) = false) : False := by
  obtain ⟨q, hq⟩ := endsWith_iff.mp hu
  exact no_two hq (ends_of h) h1 h2

/-! ## The binding of a label -/

section
variable (h : NameTab f C N)
include h

private theorem one_sym {n : Nat} {v : Nat} (hn : okS n = true) (hv : symsOf N n = [v]) {l : Label}
    (hl : l = strK n ++ "@DTPOFF") : ∃ s ∈ f.symtab, f.symtab.filter (fun t ↦ t.name ++ "@DTPOFF" == l) = [s] ∧ packS s = v := by
  have hp := vals_perm h n
  rw [hv] at hp
  obtain ⟨s, es, e⟩ := one_of hp
  refine ⟨s, (List.mem_filter.mp (es ▸ List.mem_singleton_self s)).1, ?_, e⟩
  rw [← es]
  refine List.filter_congr fun t _ ↦ ?_
  rw [app_beq _ hl, key_strK hn]

theorem tlsK_ok {l : Label} {a : Nat} (ht : tlsK N (labelKey l) a = true) : isTls l = true ∧ tlsAt f l a = true := by
  unfold tlsK at ht
  split at ht
  · next n hn =>
    obtain ⟨on, el⟩ := stem_ok hn rfl sTls_key
    refine ⟨ends_of el, ?_⟩
    split at ht
    · next v hv =>
      obtain ⟨s, hs, es, rfl⟩ := one_sym h on hv el
      obtain ⟨p, hp, hl⟩ := h.tlsSeg
      simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at ht
      rw [shndx_pack, info_pack, (size_pack (h.sizes s hs)).1, (size_pack (h.sizes s hs)).2] at ht
      unfold tlsAt
      rw [es, hp, h.tls]
      refine decide_eq_true ⟨(and15 _).mpr ht.1.1.1.1, fun c ↦ ht.1.1.1.2 (by rw [c]; rfl),
        UInt16.lt_iff_toNat_lt.mpr ht.1.1.2, by rw [hl]; exact ht.1.2, ht.2⟩
    · cases ht
  · cases ht

theorem cellK_ok {c : Nat × Nat} (hc : cellK N c = true) : cellOk f (strK c.1, c.2) = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
  split at h2
  · next n hn =>
    obtain ⟨on, el⟩ := stem_ok hn (key_strK h1) sTls_key
    split at h2
    · next v hv =>
      obtain ⟨s, hs, es, rfl⟩ := one_sym h on hv el
      unfold cellOk
      dsimp only
      rw [es]
      rwa [(size_pack (h.sizes s hs)).1] at h2
    · cases h2
  · cases h2

omit h in
private theorem filterMap_one {α β : Type} {g : α → Option β} {p : β → Bool} {b : β} :
    ∀ {L : List α}, (L.filterMap g).filter p = [b] → ∃ a, g a = some b ∧ L.filter (fun x ↦ (g x).any p) = [a]
  | [], h => by cases h
  | x :: L, h => by
    cases e : g x with
    | none =>
      rw [List.filterMap_cons_none e] at h
      obtain ⟨a, h1, h2⟩ := filterMap_one h
      refine ⟨a, h1, ?_⟩
      rw [List.filter_cons, e]
      exact h2
    | some y =>
      rw [List.filterMap_cons_some e, List.filter_cons] at h
      cases hy : p y with
      | false =>
        rw [hy] at h
        obtain ⟨a, h1, h2⟩ := filterMap_one h
        refine ⟨a, h1, ?_⟩
        rw [List.filter_cons, e, Option.any_some, hy]
        exact h2
      | true =>
        rw [hy, ite_eq_left rfl] at h
        obtain ⟨rfl, h'⟩ := List.cons.inj h
        refine ⟨x, e, ?_⟩
        rw [List.filter_cons, e, Option.any_some, hy]
        refine congrArg (x :: ·) (List.filter_eq_nil_iff.mpr fun z hz hc ↦ ?_)
        cases e2 : g z with
        | none =>
          rw [e2] at hc
          cases hc
        | some w =>
          rw [e2] at hc
          exact List.filter_eq_nil_iff.mp h' w (List.mem_filterMap.mpr ⟨z, hz, e2⟩) hc

theorem slotOf_ok {n v : Nat} (hn : okS n = true) (hv : slotOf C N n = some v) {sfx l : Label} (hl : l = strK n ++ sfx) :
    importSlot f sfx l = some v := by
  unfold slotOf at hv
  split at hv
  · next i hi =>
    cases hc : Nat.beq i.shndx 0 && Nat.beq i.add 0 && Nat.beq (C.rels.hit i.slot 8).length 1 && relroK C.frm i.slot 8 &&
        !dynK C.frm i.slot 8 with
    | false =>
      rw [hc] at hv
      cases hv
    | true =>
      rw [hc] at hv
      obtain rfl := Option.some.inj hv
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hc
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
      rw [← h.imps] at hi
      obtain ⟨r, hr, hf⟩ := filterMap_one hi
      have hm : r ∈ f.relas := (List.mem_filter.mp (hf ▸ List.mem_singleton_self r)).1
      have ef : f.relas.filter (fun r ↦ (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
          f.dynsym[r.symIdx.toNat]?.any fun s ↦ s.name ++ sfx == l) = [r] := by
        rw [← hf]
        refine List.filter_congr fun q _ ↦ ?_
        unfold impRow
        cases q.rType == R_X86_64_GLOB_DAT || q.rType == R_X86_64_JUMP_SLOT with
        | false => rfl
        | true =>
          rw [ite_eq_left rfl, Bool.true_and]
          cases f.dynsym[q.symIdx.toNat]? with
          | none => rfl
          | some s =>
            rw [Option.any_some, app_beq _ hl, key_strK hn]
            rfl
      unfold impRow at hr
      split at hr
      · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hr
        dsimp only at c1 c2 c3 c4 c5 ⊢
        have hn2 : s.name ++ sfx = l := by
          have := (List.mem_filter.mp (ef ▸ List.mem_singleton_self r)).2
          rw [hs] at this
          exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp this).2
        have ht : f.relas.filter (f.relaTouches r.offset 8) = [r] := by
          obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp c3
          rw [h.hit_filter, hq]
          have : r ∈ C.rels.hit r.offset 8 := by
            rw [← h.hit_filter]
            refine List.mem_filter.mpr ⟨hm, ?_⟩
            rw [h.touch_eq hm]
            rw [hits_iff]
            omega
          rw [hq] at this
          rw [List.mem_singleton.mp this]
        unfold importSlot
        rw [ef]
        dsimp only
        rw [hs]
        dsimp only
        refine ite_eq_left ⟨hn2, UInt16.toNat_inj.mp c1, Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c2), ht, ?_, h.now,
          h.loader, ?_⟩
        · rw [h.relro_eq]
          exact c4
        · rw [h.writes_eq]
          exact c5
      · cases hr
  · cases hv

theorem execK_ok {a k : Nat} (he : execK C a k = true) : f.isExecNonWritable a k = true := by
  unfold execK at he
  have hs : C.frm.segs = f.loadSegments.map segOf := by rw [← h.frame]; rfl
  rw [hs, List.find?_map] at he
  have hg : ((fun s : Seg ↦ Nat.ble s.lo a && Nat.ble (a + k) s.hi) ∘ segOf) =
      fun p : Phdr ↦ decide (p.pVaddr ≤ a) && decide (a + k ≤ p.pVaddr + p.pFilesz) := by
    funext p
    simp only [Function.comp_apply, segOf, ← Nat.ble_eq, Bool.decide_eq_true]
  rw [hg] at he
  cases e : f.loadSegments.find? fun p ↦ decide (p.pVaddr ≤ a) && decide (a + k ≤ p.pVaddr + p.pFilesz) with
  | none =>
    rw [e] at he
    cases he
  | some p =>
    rw [e] at he
    simp only [Option.map_some, segOf, Bool.and_eq_true, Nat.ble_eq] at he
    have : f.findLoadSegment a k = some p := by
      unfold File.findLoadSegment
      rw [List.find?_eq_some_iff_append] at e ⊢
      obtain ⟨e1, as, bs, e2, e3⟩ := e
      refine ⟨?_, as, bs, e2, fun x hx ↦ ?_⟩
      · rw [e1, Bool.true_and, h.size_eq]
        exact decide_eq_true he.2
      · have := e3 x hx
        rw [Bool.not_eq_true'] at this ⊢
        rw [this, Bool.false_and]
    unfold File.isExecNonWritable File.vaddrFlags
    rw [this]
    exact Bool.and_eq_true_iff.mpr he.1

omit h in
private theorem byte_eq (t : NatTree) (i : Nat) : (imgByte t i).toNat = byteN t i := by
  unfold imgByte
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_mod _ _

theorem viaK_ok {a v : Nat} (hv : viaK C a v = true) : jumpsVia f a v = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hv
  unfold jumpsVia
  rw [execK_ok h h1, Bool.true_and]
  split at h2
  · next o ho =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h2
    obtain ⟨⟨b0, b1⟩, hw⟩ := h2
    rw [h.place_bytes ho, Option.any_some]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, Nat.add_zero]
    have word : leNat [imgByte C.t (o + 2), imgByte C.t (o + 3), imgByte C.t (o + 4), imgByte C.t (o + 5)] =
        wordN C.t (o + 2) := by
      simp only [leNat, byte_eq, wordN, Nat.add_assoc, Nat.reduceAdd]
    rw [word]
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · rw [show imgByte C.t o = 0xFF from UInt8.toNat_inj.mp ((byte_eq _ _).trans b0),
        show imgByte C.t (o + 1) = 0x25 from UInt8.toNat_inj.mp ((byte_eq _ _).trans b1)]
      rfl
    · exact hw
  · cases h2

theorem idx_ok {a : Nat} (hi : (match placeK C a 16 with
    | some o => bytesK C.t (o + 8) (List.replicate 8 0)
    | none => false) = true) : indexAt f a = true := by
  split at hi
  · next o ho =>
    unfold indexAt
    rw [h.place_bytes ho, Option.any_some, beq_iff_eq]
    refine Eq.trans ?_ (bytesK_eq hi)
    simp [List.range, List.range.loop, Nat.add_assoc]
  · cases hi

omit h in
private theorem relaxed_keys : relaxedTls.map labelKey = relaxedK := by decide +kernel

omit h in
private theorem relaxed_ends : relaxedK.all (fun k ↦ (stem sIdx k).isSome && noEnd sTls k) = true := by decide +kernel

/-- **The test of a label is `bindsAt`.** -/
theorem bindK_ok {l : Label} {a : Nat} (hb : bindK C N (labelKey l) a = true) : bindsAt f l a = true ∧ a < 2 ^ 64 := by
  obtain ⟨h0, hb⟩ := Bool.and_eq_true_iff.mp hb
  refine ⟨?_, Nat.blt_eq.mp h0⟩
  unfold bindsAt isTls
  rcases Bool.or_eq_true_iff.mp hb with hb | hb
  · rcases Bool.or_eq_true_iff.mp hb with hb | hb
    · obtain ⟨t1, t2⟩ := tlsK_ok h hb
      rw [ite_eq_left (show l.endsWith "@DTPOFF" = true from t1)]
      exact t2
    · obtain ⟨hb, b3⟩ := Bool.and_eq_true_iff.mp hb
      obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.mp hb
      obtain ⟨k, hk, e⟩ := List.any_eq_true.mp b1
      have e := Nat.eq_of_beq_eq_true e
      obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp relaxed_ends k hk)
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp e1
      obtain ⟨-, el⟩ := stem_ok hn e sIdx_key
      have hm : l ∈ relaxedTls := by
        rw [← relaxed_keys] at hk
        obtain ⟨m, hm, e'⟩ := List.mem_map.mp hk
        rwa [labelKey_inj (e.trans e'.symm)]
      rw [ite_eq_right (by rw [noEnd_sound e2 e sTls_key]; exact Bool.false_ne_true), ite_eq_left (ends_of el), List.contains_iff_mem.mpr hm, b2,
        idx_ok h b3]
      rfl
  · obtain ⟨n0, hb⟩ := Bool.and_eq_true_iff.mp hb
    rcases Bool.or_eq_true_iff.mp hb with hb | hb
    · rcases Bool.or_eq_true_iff.mp hb with hb | hb
      · simp only [plainK, Bool.and_eq_true, Bool.or_eq_true] at hb
        obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := hb
        rw [noEnd_sound e1 rfl sTls_key, noEnd_sound e2 rfl sGot_key, noEnd_sound e3 rfl sPlt_key, noEnd_sound e4 rfl sIdx_key, n0]
        simp only [Bool.false_eq_true, ite_false, Bool.true_and, Bool.or_eq_true]
        exact e5.imp (dotL_sound · rfl) (symK_ok h)
      · unfold gotK at hb
        split at hb
        · next n hn =>
          obtain ⟨on, el⟩ := stem_ok hn rfl sGot_key
          split at hb
          · next v hv =>
            rw [ite_eq_right fun c ↦ no_two el c (by decide) (by decide), ite_eq_right fun c ↦ no_two el c (by decide) (by decide),
              ite_eq_left (ends_of el), slotOf_ok h on hv el, Nat.eq_of_beq_eq_true hb, n0, Bool.true_and]
            exact beq_self_eq_true _
          · cases hb
        · cases hb
    · unfold pltK at hb
      split at hb
      · next n hn =>
        obtain ⟨on, el⟩ := stem_ok hn rfl sPlt_key
        split at hb
        · next v hv =>
          rw [ite_eq_right fun c ↦ no_two' el c (by decide) (by decide), ite_eq_right fun c ↦ no_two' el c (by decide) (by decide),
            ite_eq_right fun c ↦ no_two' el c (by decide) (by decide), ite_eq_left (ends_of el), slotOf_ok h on hv el, n0, Bool.true_and]
          exact viaK_ok h hb
        · cases hb
      · cases hb

theorem libK_ok {A : KTree} {n k : Nat} (hl : libK A n N k = true) :
    look A n (labelKey (strK k)) = none ∧ (strK k).contains '@' = false ∧ definedIn f (strK k) = false := by
  simp only [libK, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, List.isEmpty_iff] at hl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
  refine ⟨by rwa [key_strK h1], ?_, ?_⟩
  · rw [String.contains_char_eq, decide_eq_false_iff_not]
    unfold strK
    rw [String.toList_ofList]
    have : ∀ n k, okK n k = true → hasDig 65 n k = false → '@' ∉ charsK n k := by
      intro n
      induction n with
      | zero => intro k _ _ hm; cases hm
      | succ n ih =>
        intro k hk hd hm
        unfold okK at hk
        unfold hasDig at hd
        unfold charsK at hm
        cases e : Nat.beq k 0 with
        | true =>
          rw [e] at hm
          cases hm
        | false =>
          rw [e, Bool.cond_false] at hk hd hm
          simp only [Bool.and_eq_true, Nat.ble_eq] at hk
          obtain ⟨d1, d2⟩ := Bool.or_eq_false_iff.mp hd
          rcases List.mem_cons.mp hm with hm | hm
          · have hv : ∀ m < 128, '@' = Char.ofNat m → m = 64 := by decide
            have := hv (k % 257 - 1) (by omega) hm
            rw [show k % 257 = 65 by omega] at d1
            cases d1
          · exact ih _ hk.2 d2 hm
    exact this _ _ h1 h3
  · have hp := defined_perm h (strK k)
    rw [key_strK h1, h4] at hp
    have := List.map_eq_nil_iff.mp (List.perm_nil.mp hp)
    unfold definedIn
    rw [← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨s, hs, hc⟩
    exact List.filter_eq_nil_iff.mp this s hs hc

end

/-! ## The whole test -/

theorem allT_mem {p : Nat → Nat → Bool} {n : Nat} : ∀ {T : KTree}, allT p n T = true → ∀ x ∈ T.entries, x.2.1 < n → p x.1 x.2.2 = true
  | .tip, _, _, hx, _ => by cases hx
  | .node k i a l r, h, x, hx, hi => by
    obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp hx with hx | hx
    · exact allT_mem h2 x hx hi
    · rcases List.mem_cons.mp hx with rfl | hx
      · rwa [show Nat.blt i n = true from Nat.blt_eq.mpr hi] at h1
      · exact allT_mem h3 x hx hi

/-- The walk in pieces: one piece for each subtree. -/
theorem allT_node {p : Nat → Nat → Bool} {n k i a : Nat} {l r : KTree} (h : (bif Nat.blt i n then p k a else true) = true)
    (hl : allT p n l = true) (hr : allT p n r = true) : allT p n (.node k i a l r) = true := by
  unfold allT
  rw [h, hl, hr]
  rfl

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {P lib : List (FlatSec Instr ConstExpr)} {A : KTree} {n : Nat}

/-- An entry of the first list: the test of the walk, and the look-up. -/
theorem own_look {E L : List (Nat × Nat)} (hA : isTab A (E ++ L) = true) {p : Nat → Nat → Bool} (hb : allT p E.length A = true)
    {x : Nat × Nat} (hx : x ∈ E) : p x.1 x.2 = true ∧ (x.2 < 2 ^ 64 → look A E.length x.1 = some x.2) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hg := passOk_get (Bool.and_eq_true_iff.mp hA).1 j (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hj, Nat.zero_add] at hg
  refine ⟨allT_mem hb _ (KTree.get_mem hg) hj, fun h ↦ ?_⟩
  unfold look
  rw [hg]
  dsimp only
  rw [Nat.blt_eq.mpr hj, Nat.blt_eq.mpr h]
  rfl

/-- The labels in one section's operands, from their numbers `ks`: `hk` is `rfl` for a literal function. -/
theorem refs_of {adr : Label → Option Nat} (ha : ∀ l, adr l = look A n (labelKey l)) {s : FlatSec Instr ConstExpr} {ks : List Nat}
    (hs : (s.prog.flatMap fun
      | .instr i => instrLabels i
      | _ => []) = ks.map strK) (hk : ks.all (fun k ↦ okS k && (look A n k).isSome) = true) :
    (s.prog.all fun
      | .instr i => (instrLabels i).all fun l ↦ (adr l).isSome
      | _ => true) = true := by
  rw [List.all_eq_true]
  intro d hd
  split
  · next i =>
    rw [List.all_eq_true]
    intro l hl
    have : l ∈ ks.map strK := by
      rw [← hs]
      exact List.mem_flatMap.mpr ⟨_, hd, hl⟩
    obtain ⟨k, hm, rfl⟩ := List.mem_map.mp this
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hk k hm)
    rwa [ha, key_strK h1]
  · rfl

/-- **`namesOk` from the tests on the numbers.** `hown`, `hA`: the layout's certificate has them. -/
theorem namesOk_of_fast (h : NameTab f C N) (hown : (lay.rawSectionsExt spec P).all ownOk = true)
    (hA : isTab A (codeTab (lay.rawSectionsExt spec P) ++ codeTab lib) = true)
    (hn : Nat.beq (n + (codeTab lib).length) A.count = true) (hb : allT (bindK C N) n A = true)
    {cs : List (Nat × Nat)} (hc : proveImageAll.locals = cs.map fun c ↦ (strK c.1, c.2)) (hc' : cs.all (cellK N) = true)
    {ks : List Nat} (hl : secLabels lib = ks.map strK) (hl' : ks.all (libK A n N) = true)
    (hrefs : ((lay.rawSectionsExt spec P).all fun s ↦ s.prog.all fun
      | .instr i => (instrLabels i).all fun l ↦ (layoutAddr spec lay P l).isSome
      | _ => true) = true) :
    namesOk f (layoutAddr spec lay P) (lay.rawSectionsExt spec P) lib = true := by
  have ha : ∀ l, layoutAddr spec lay P l = look A n (labelKey l) := layoutAddr_look hA hn
  have hf := codeTab_fst _ (List.all_eq_true.mp hown)
  have hlen : (codeTab (lay.rawSectionsExt spec P)).length = n := by
    have := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hA).2
    have := Nat.eq_of_beq_eq_true hn
    rw [List.length_append] at *
    omega
  have own : ∀ l ∈ secLabels (lay.rawSectionsExt spec P), (layoutAddr spec lay P l).any (bindsAt f l) = true := fun l hl ↦ by
    have hm : labelKey l ∈ (codeTab (lay.rawSectionsExt spec P)).map (·.1) := by
      rw [hf]
      exact List.mem_map_of_mem hl
    obtain ⟨x, hm, e⟩ := List.mem_map.mp hm
    obtain ⟨h1, h2⟩ := own_look hA (hlen.symm ▸ hb) hm
    obtain ⟨h3, h4⟩ := bindK_ok h (e ▸ h1)
    rw [ha, ← e, ← hlen, h2 h4]
    exact h3
  have hL : ∀ l ∈ secLabels lib, layoutAddr spec lay P l = none ∧ l.contains '@' = false ∧ definedIn f l = false := fun l hm ↦ by
    rw [hl] at hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    rw [ha]
    exact libK_ok h (List.all_eq_true.mp hl' k hk)
  have tls_at : ∀ l : Label, isTls l = true → l.contains '@' = true := fun l ht ↦ by
    obtain ⟨r, rfl⟩ := endsWith_iff.mp ht
    rw [String.contains_char_eq, decide_eq_true_iff, String.toList_append]
    exact List.mem_append_right _ (by decide)
  unfold namesOk tlsOk
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr own, List.all_eq_true.mpr fun c hm ↦ ?_⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr fun l hm ↦ ?_, decide_eq_true ?_⟩, List.all_eq_true.mpr fun l hm ↦ ?_⟩⟩, hrefs⟩,
    List.all_eq_true.mpr fun l hm ↦ ?_⟩
  · rw [hc] at hm
    obtain ⟨c', hm', rfl⟩ := List.mem_map.mp hm
    exact cellK_ok h (List.all_eq_true.mp hc' c' hm')
  · rw [Bool.not_eq_true']
    refine Bool.eq_false_iff.mpr fun ht ↦ ?_
    exact absurd (hL l hm).2.1 (by rw [tls_at l ht]; decide)
  · have := isTab_nodup hA
    rw [List.map_append] at this
    have := (List.nodup_append.mp this).1
    rw [hf] at this
    exact (nodup_of_labelKeys this).filter _
  · obtain ⟨hm, ht⟩ := List.mem_filter.mp hm
    have := own l hm
    cases e : layoutAddr spec lay P l with
    | none =>
      rw [e] at this
      cases this
    | some a =>
      rw [e, Option.any_some] at this
      unfold bindsAt at this
      rwa [ite_eq_left ht] at this
  · obtain ⟨h1, h2, h3⟩ := hL l hm
    rw [h1, h2, h3]
    rfl

end

#guard_axioms vals_perm
#guard_axioms bindK_ok
#guard_axioms refs_of
#guard_axioms namesOk_of_fast

end ProverAsm.Runtime.X64
