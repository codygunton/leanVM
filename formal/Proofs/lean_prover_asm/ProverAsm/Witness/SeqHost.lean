module

public import Bridge.Elf.X64.BinaryBridge
public import ProverAsm.Witness.Bits
public import ProverAsm.Runtime.LibcWitness.ThreadBase
import ProverAsm.Heavy

/-!
# The combined witness, part 3: a host for many functions

`mkX64Host` builds a host from a layout with at most 65536 directives (`X64ElfLayout.structuralOk`). The ingested prover
has about 258000. `seqHost` has no such bound. It puts the directives one after the other from the address `0` and gives
each instruction 4 bytes, so its addresses need no check, only a bound on the sum.

- `seqHost p`: the host of the program `p`, for less than `2 ^ 64` bytes.
- `seq_label`: a label's address is the number of bytes before it.
- `Fn`, `fns_placed`: each function of a list is `Placed`. The kernel checks one function at a time, in one pass
  (`scan`): its labels are different and are its symbol or start with its own prefix. No step looks at two codes
  together. The one check of all functions together is that their symbols and prefixes are different.
-/

namespace ProverAsm.Witness.SeqHost

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Witness.Bits

@[expose] public section

/-! ## The host -/

/-- The bytes of a directive: 4 for an instruction, an alignment or a no-op. -/
def unit : Directive → Nat
  | .instr _ => 4
  | .label _ => 0
  | .byteArray a => a.size
  | .word n _ => n
  | .align _ _ => 4
  | .nop _ => 4
  | .nops n => n

/-- The bytes of a program. -/
def bytes (p : Program) : Nat := (p.map unit).sum

/-- The sizes of `seqHost`'s layout, from the address `0`. -/
def seqSizes : Sizes where
  start := 0
  instrSize := fun _ ↦ 4
  instrSize_pos := fun _ => by decide
  alignSize := fun _ ↦ 4

theorem seq_size (d : Directive) (i : Nat) : seqSizes.size d i = unit d := by cases d <;> rfl

theorem seq_sizes (p : Program) : (seqSizes.apply p).program.map (·.size) = p.map unit := by
  apply List.ext_getElem?
  intro i
  unfold Sizes.apply
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  cases p[i]? with
  | none => rfl
  | some d => exact congrArg some (seq_size d i)

theorem seq_before (p : Program) (n : Nat) : (seqSizes.apply p).sizeBefore n = bytes (p.take n) := by
  unfold Kraken.Executable.sizeBefore bytes
  rw [List.map_take, seq_sizes, ← List.map_take]

theorem seq_total (p : Program) : (seqSizes.apply p).sizeBefore (seqSizes.apply p).program.length = bytes p := by
  have hl : (seqSizes.apply p).program.length = p.length := List.length_mapIdx
  rw [seq_before, hl, List.take_length]

/-- **The host of a program**, one directive after the other from the address `0`. -/
@[instance_reducible]
def seqHost (p : Program) (hb : bytes p < 2 ^ 64) : Host where
  prog := p
  tp := ProverAsm.Runtime.LibcWitness.modelTp
  layout := seqSizes.toLayout p
  library := .none _ _
  refuses := True
  secs := []
  secs_law := by simp
  addr_determines_offset := by
    rw [Sizes.toLayout_apply]
    intro j k h
    refine executable_addr_determines_offset_of_noWrap _ ?_ j k h
    have h0 : (seqSizes.apply p).startAddr.toBitVec.toNat = 0 := by
      show (0 : Int64).toBitVec.toNat = 0
      decide
    rw [seq_total, h0]
    omega

variable {p : Program} {hb : bytes p < 2 ^ 64}

theorem seq_addr (k : Nat) : @Host.addrOf (seqHost p hb) k = Int64.ofNat (bytes (p.take k)) := by
  have h : (seqSizes.apply p).addrOf k = Int64.ofNat (bytes (p.take k)) := by
    unfold Kraken.Executable.addrOf
    rw [seq_before]
    show (0 : Int64) + Int64.ofNat _ = _
    exact Int64.zero_add _
  rw [← Sizes.toLayout_apply] at h
  exact h

/-- A function of the program is placed, if the program's labels are different. -/
theorem seq_placed (hn : (progLabels p).Nodup) {F : List Directive} {k : Nat} (h : F.IsInfixAt p k) :
    @Placed (seqHost p hb) F k := by
  refine ⟨h, fun j hj => ?_⟩
  have hg := List.isInfixAt_iff_getElem?.mp h j hj
  cases hd : F[j] with
  | label l =>
    rw [hd] at hg
    obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp hg
    exact findIdx?_label_of_nodup p hn hk he
  | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial

/-- **A label is at the number of bytes before it.** -/
theorem seq_label (hn : (progLabels p).Nodup) {k : Nat} {l : Label} (h : p[k]? = some (.label l)) :
    @Kraken.Labels.label! (@instLabelsOfHost (seqHost p hb)) l = Int64.ofNat (bytes (p.take k)) := by
  obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp h
  exact (@label_eq_addrOf (seqHost p hb) l k (findIdx?_label_of_nodup p hn hk he)).trans (seq_addr k)

/-! ## The owner of a label -/

/-- The bytes of a label. -/
def lbytes (l : Label) : List UInt8 := l.toByteArray.data.toList

/-- The kinds of labels that start with `.L` and have an underscore, but are not local to a function. -/
def otherKinds : List (List UInt8) := [[46, 76, 67, 80, 73], [46, 76, 74, 84, 73], [46, 76, 115, 119, 105]]

/-- **The owner of a label**, from its bytes: for a function's local label `.L<Function>_<k>` the number of
`.L<Function>`, for each other label its own number. -/
def ownBytes (bs : List UInt8) : Nat :=
  if (bs.take 2 == [46, 76] && !(otherKinds.elem (bs.take 5))) = true then encBytes (bs.takeWhile (· != 95))
  else encBytes bs

def ownOf (l : Label) : Nat := ownBytes (lbytes l)

/-- The prefix `.L<Function>` of a function's local labels: at least 5 bytes, no underscore, no other kind. -/
def preOk (bs : List UInt8) : Bool :=
  Nat.ble 5 bs.length && (bs.take 2 == [46, 76] && (!(otherKinds.elem (bs.take 5)) && bs.all (· != 95)))

theorem ownBytes_pre {P r : List UInt8} (hp : preOk P = true) : ownBytes (P ++ 95 :: r) = encBytes P := by
  unfold preOk at hp
  obtain ⟨h1, hp⟩ := (Bool.and_eq_true _ _).mp hp
  obtain ⟨h2, hp⟩ := (Bool.and_eq_true _ _).mp hp
  obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hp
  have h1 := Nat.le_of_ble_eq_true h1
  have hc : (P.take 2 == [46, 76] && !(otherKinds.elem (P.take 5))) = true := (Bool.and_eq_true _ _).mpr ⟨h2, h3⟩
  unfold ownBytes
  rw [List.take_append_of_le_length (show 2 ≤ P.length by omega), List.take_append_of_le_length h1, ite_eq_left hc,
    List.takeWhile_append_of_pos (List.all_eq_true.mp h4),
    List.takeWhile_cons_of_neg (p := fun x : UInt8 ↦ x != 95) (a := 95) (by decide), List.append_nil]

/-! ## The number of a label starts with the number of its prefix -/

theorem enc_append : ∀ a b : List UInt8, encBytes (a ++ b) = encBytes a + 257 ^ a.length * encBytes b
  | [], b => by
    show encBytes b = 0 + 257 ^ 0 * encBytes b
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | x :: a, b => by
    show x.toNat + 1 + 257 * encBytes (a ++ b) = x.toNat + 1 + 257 * encBytes a + 257 ^ (a.length + 1) * encBytes b
    rw [enc_append a b, Nat.pow_succ, Nat.mul_comm (257 ^ a.length) 257, Nat.mul_assoc, Nat.mul_add]
    omega

theorem enc_lt : ∀ a : List UInt8, encBytes a < 257 ^ a.length
  | [] => by decide
  | x :: a => by
    show x.toNat + 1 + 257 * encBytes a < 257 ^ (a.length + 1)
    have h := enc_lt a
    have hx := x.toNat_lt
    rw [Nat.pow_succ]
    omega

theorem enc_mod (bs : List UInt8) (k : Nat) : encBytes bs % 257 ^ k = encBytes (bs.take k) := by
  rcases Nat.le_total k bs.length with h | h
  · have hl : (bs.take k).length = k := by rw [List.length_take, Nat.min_eq_left h]
    have e : encBytes bs = encBytes (bs.take k) + 257 ^ k * encBytes (bs.drop k) := by
      have := enc_append (bs.take k) (bs.drop k)
      rwa [List.take_append_drop, hl] at this
    have hlt := enc_lt (bs.take k)
    rw [hl] at hlt
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [List.take_of_length_le h]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (enc_lt bs) (Nat.pow_le_pow_right (by decide) h))

/-- A label whose number starts with the number of `<pre>_` is local to `pre`. -/
theorem own_local {l pre : Label} (hp : preOk (lbytes pre) = true)
    (h : labelKey l % 257 ^ ((lbytes pre).length + 1) = labelKey pre + 96 * 257 ^ (lbytes pre).length) :
    ownOf l = labelKey pre := by
  have h1 : (lbytes l).take ((lbytes pre).length + 1) = lbytes pre ++ [95] := by
    apply encBytes_inj
    rw [← enc_mod, enc_append]
    have e : encBytes [95] = 96 := rfl
    rw [e, Nat.mul_comm _ 96]
    exact h
  have h2 : lbytes l = lbytes pre ++ 95 :: (lbytes l).drop ((lbytes pre).length + 1) := by
    have h2 := (List.take_append_drop ((lbytes pre).length + 1) (lbytes l)).symm
    rw [h1, List.append_assoc] at h2
    exact h2
  exact (congrArg ownBytes h2).trans (ownBytes_pre hp)

/-! ## One pass over a function -/

/-- **One pass over the code of a function.** Each label is the function's symbol (its number is `kS`) or a local label
(its number modulo `w` is `kP`), and has a new bit modulo `m`. The bytes are at most `b`. -/
noncomputable def scan (kS kP w m : Nat) (p : Program) : Nat → Nat → Bool :=
  @List.rec Directive (fun _ ↦ Nat → Nat → Bool) (fun _ _ ↦ true)
    (fun d _ ih seen b ↦ match d with
      | .label l => (Nat.beq (labelKey l) kS || Nat.beq (Nat.mod (labelKey l) w) kP) &&
          (!(hasBit seen (Nat.mod (labelKey l) m)) && ih (addBit seen (Nat.mod (labelKey l) m)) b)
      | .instr _ => Nat.ble 4 b && ih seen (Nat.sub b 4)
      | .byteArray a => Nat.ble a.size b && ih seen (Nat.sub b a.size)
      | .word n _ => Nat.ble n b && ih seen (Nat.sub b n)
      | .align _ _ => Nat.ble 4 b && ih seen (Nat.sub b 4)
      | .nop _ => Nat.ble 4 b && ih seen (Nat.sub b 4)
      | .nops n => Nat.ble n b && ih seen (Nat.sub b n)) p

theorem scan_sound {kS kP w m : Nat} : ∀ (p : Program) (seen b : Nat), scan kS kP w m p seen b = true →
    (progLabels p).Nodup ∧ (∀ l ∈ progLabels p, (labelKey l = kS ∨ Nat.mod (labelKey l) w = kP) ∧
      hasBit seen (Nat.mod (labelKey l) m) = false) ∧ bytes p ≤ b
  | [], _, b, _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, Nat.zero_le b⟩
  | d :: p, seen, b, h => by
    have step : ∀ n, unit d = n → progLabels (d :: p) = progLabels p →
        (Nat.ble n b && scan kS kP w m p seen (Nat.sub b n)) = true →
        (progLabels (d :: p)).Nodup ∧ (∀ l ∈ progLabels (d :: p), (labelKey l = kS ∨ Nat.mod (labelKey l) w = kP) ∧
          hasBit seen (Nat.mod (labelKey l) m) = false) ∧ bytes (d :: p) ≤ b := by
      intro n hn hl h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨g1, g2, g3⟩ := scan_sound p seen (Nat.sub b n) h2
      have h1 := Nat.le_of_ble_eq_true h1
      have g3 : bytes p ≤ b - n := g3
      have e : bytes (d :: p) = unit d + bytes p := rfl
      rw [hl]
      exact ⟨g1, g2, by omega⟩
    cases d with
    | label l =>
      have h : ((Nat.beq (labelKey l) kS || Nat.beq (Nat.mod (labelKey l) w) kP) &&
          (!(hasBit seen (Nat.mod (labelKey l) m)) && scan kS kP w m p (addBit seen (Nat.mod (labelKey l) m)) b)) =
          true := h
      obtain ⟨ho, h⟩ := (Bool.and_eq_true _ _).mp h
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨g1, g2, g3⟩ := scan_sound p _ b h.2
      have e : progLabels (.label l :: p) = l :: progLabels p := rfl
      have eb : bytes (.label l :: p) = 0 + bytes p := rfl
      rw [e, eb, Nat.zero_add]
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, g1⟩, fun l' hl' => ?_, g3⟩
      · exact Bool.noConfusion ((hasBit_self seen (Nat.mod (labelKey l) m)).symm.trans (g2 l hm).2)
      · rcases List.mem_cons.mp hl' with e | hl'
        · rw [e]
          exact ⟨((Bool.or_eq_true _ _).mp ho).imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true, h.1⟩
        · exact ⟨(g2 l' hl').1, hasBit_old (g2 l' hl').2⟩
    | instr _ => exact step 4 rfl rfl h
    | byteArray a => exact step a.size rfl rfl h
    | word n _ => exact step n rfl rfl h
    | align _ _ => exact step 4 rfl rfl h
    | nop _ => exact step 4 rfl rfl h
    | nops n => exact step n rfl rfl h

/-- **The check of one function**: its symbol, the prefix of its local labels, a modulus for the labels' bits, a bound
on its bytes, and its code. -/
noncomputable def fnOk (sym pre : Label) (m size : Nat) (code : Program) : Bool :=
  preOk (lbytes pre) && (Nat.beq (ownOf sym) (labelKey sym) &&
    scan (labelKey sym) (labelKey pre + 96 * 257 ^ (lbytes pre).length) (257 ^ ((lbytes pre).length + 1)) m code 0 size)

/-- **A pinned function for the host**, with the check of this function alone. State the check as a theorem of its
own. -/
structure Fn where
  sym : Label
  pre : Label
  mod : Nat
  size : Nat
  code : Program
  ok : fnOk sym pre mod size code = true

/-- The owners of a function's labels. -/
def Fn.own (f : Fn) : List Nat := [labelKey f.sym, labelKey f.pre]

theorem Fn.sound (f : Fn) :
    (progLabels f.code).Nodup ∧ (∀ l ∈ progLabels f.code, ownOf l ∈ f.own) ∧ bytes f.code ≤ f.size := by
  have h := f.ok
  unfold fnOk at h
  obtain ⟨hp, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hs, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨g1, g2, g3⟩ := scan_sound _ _ _ h
  refine ⟨g1, fun l hl => ?_, g3⟩
  rcases (g2 l hl).1 with e | e
  · rw [labelKey_inj e, Nat.eq_of_beq_eq_true hs]
    exact List.mem_cons_self
  · rw [own_local hp e]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-! ## One function after the other -/

theorem progLabels_append (p q : Program) : progLabels (p ++ q) = progLabels p ++ progLabels q :=
  List.filterMap_append

theorem bytes_append (p q : Program) : bytes (p ++ q) = bytes p + bytes q := by
  unfold bytes
  rw [List.map_append, List.sum_append]

/-- The program of a list of functions. -/
def joined (fs : List Fn) : Program := (fs.map (·.code)).flatten

theorem joined_cons (f : Fn) (fs : List Fn) : joined (f :: fs) = f.code ++ joined fs := rfl

theorem joined_bytes : ∀ fs : List Fn, bytes (joined fs) ≤ (fs.map (·.size)).sum
  | [] => Nat.le_refl 0
  | f :: fs => by
    rw [joined_cons, bytes_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add f.sound.2.2 (joined_bytes fs)

/-- The owner of a label of the joined program is one of the functions' owners. -/
theorem joined_owned : ∀ {fs : List Fn} {l : Label}, l ∈ progLabels (joined fs) → ownOf l ∈ fs.flatMap (·.own)
  | [], _, h => absurd h List.not_mem_nil
  | f :: fs, l, h => by
    rw [joined_cons, progLabels_append] at h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_flatMap.mpr ⟨f, List.mem_cons_self, f.sound.2.1 l h⟩
    · obtain ⟨g, hg, h'⟩ := List.mem_flatMap.mp (joined_owned h)
      exact List.mem_flatMap.mpr ⟨g, List.mem_cons_of_mem _ hg, h'⟩

/-- **The labels of all functions are different**, from the check of each function and different owners. -/
theorem joined_nodup : ∀ {fs : List Fn}, (fs.flatMap (·.own)).Nodup → (progLabels (joined fs)).Nodup
  | [], _ => List.nodup_nil
  | f :: fs, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨-, h2, h3⟩ := List.pairwise_append.mp h
    rw [joined_cons, progLabels_append]
    exact List.pairwise_append.mpr ⟨f.sound.1, joined_nodup h2, fun l hl l' hl' he =>
      h3 _ (f.sound.2.1 l hl) _ (joined_owned hl') (congrArg ownOf he)⟩

/-- Each function has a place in the joined program: it comes first, or it is in the rest. -/
theorem joined_infix : ∀ {fs : List Fn} {f : Fn}, f ∈ fs → ∃ k, f.code.IsInfixAt (joined fs) k
  | [], _, h => absurd h List.not_mem_nil
  | g :: fs, f, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, ⟨joined fs, rfl⟩⟩
    · obtain ⟨k, t, ht⟩ := joined_infix h
      refine ⟨g.code.length + k, t, ?_⟩
      rw [ht, joined_cons, List.drop_append]
      rw [List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]

/-- **The host of a list of functions.** -/
@[instance_reducible]
def fnHost (fs : List Fn) (hs : (fs.map (·.size)).sum < 2 ^ 64) : Host :=
  seqHost (joined fs) (Nat.lt_of_le_of_lt (joined_bytes fs) hs)

/-- **Each function of the list is placed.** The kernel has checked each function alone (`Fn.ok`). The one premise about
all of them is that their owners are different numbers. -/
theorem fns_placed {fs : List Fn} (hs : (fs.map (·.size)).sum < 2 ^ 64) (ht : (fs.flatMap (·.own)).Nodup) {f : Fn}
    (hf : f ∈ fs) : ∃ k, @Placed (fnHost fs hs) f.code k := by
  obtain ⟨k, hk⟩ := joined_infix hf
  exact ⟨k, seq_placed (joined_nodup ht) hk⟩

end

#guard_axioms seq_label
#guard_axioms Fn.sound
#guard_axioms fns_placed

end ProverAsm.Witness.SeqHost
