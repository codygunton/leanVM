module

public import ProverAsm.Runtime.LibcWitness.ContractLib
public import ProverX64V3Clmul.Runtime.BodyOff
public import ProverAsm.Runtime.LibcWitness.Heap
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Runtime.AtomicLoad
public import ProverX64V3Clmul.Runtime.LibraryAnswers
import ProverAsm.Heavy

/-!
# A program beside the library that does what its contracts allow

`contractHost rt tb e more` is the program of a host with data at the library's entries, beside `contractLib`. It has the same labels and the same addresses, and each function of the program that holds no entry is placed there as before (`contract_placed`).

`Meets`: each answer of the library of a host is as the contracts say. It is so at `contractHost` (`contract_meets`), and where a part of the program is data in place of code (`Meets.mask`). The contracts follow from it, each in one step.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.LibStep NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Cause ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.DispKit

@[expose] public section

/-- **Each answer of the library is as the contracts of `Fn` say.** -/
structure Meets [Host] (rt : Runtime) (tb e : BitVec 64) : Prop where
  entry : ∀ f : Fn, Host.library.entry (Kraken.label! f.label)
  ans : ∀ (f : Fn) (s t : MachineState), s.pc = Kraken.label! f.label → Host.library.ans s t → f.Ok rt tb e s.data t

/-- The place of the label `l` in the text `G`, and of the first directive after it that is no label. -/
def spot (G : List Directive) (l : Label) : Nat × Nat :=
  let i := G.findIdx (·.isLabel l)
  (i, i + (G.drop i).findIdx fun d ↦ match d with | .label _ => false | _ => true)

/-- An instruction at the place `p` of `G`, only labels from `i` on before it, and the label `l` at `i`. -/
def spotOk (G : List Directive) (l : Label) : Bool :=
  let i := (spot G l).1
  let p := (spot G l).2
  decide (i ≤ p) && (match G[i]? with | some (.label l') => l' == l | _ => false) && ((List.range (p - i)).all fun d ↦ match G[i + d]? with | some (.label _) => true | _ => false) && match G[p]? with | some (.instr _) => true | _ => false

/-- **The text `G` has each function of the library**, each at an instruction of its own. -/
def spotsOk (G : List Directive) : Bool := (Fn.all.all fun f ↦ spotOk G f.label) && decide (Fn.all.map fun f ↦ (spot G f.label).2).Nodup

/-- The program has data at the library's entries. -/
theorem entry_data [K : Host] (k : Nat) (d : Directive) (hd : (K.mask (AtBad LibEntry)).prog[k]? = some d) (hz : 0 < (K.mask (AtBad LibEntry)).layout.size k)
    (he : @LibEntry (@instLabelsOfHost (K.mask (AtBad LibEntry))) (@Host.addrOf (K.mask (AtBad LibEntry)) k)) : IsData d := by
  rw [show (K.mask (AtBad LibEntry)).prog[k]? = _ from maskProg_getElem? (M := AtBad LibEntry) k] at hd
  obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
  rw [show (K.mask (AtBad LibEntry)).layout.size k = _ from mask_size (M := AtBad LibEntry) k] at hz
  rw [mask_inst, mask_addrOf] at he
  unfold maskAt
  rw [ite_eq_left ⟨he, hz⟩]
  trivial

/-- **The program of `K` beside the library.** -/
@[instance_reducible] noncomputable def contractHost (K : Host) (rt : Runtime) (tb e : BitVec 64) (more : MachineState → MachineState → Prop) : Host :=
  (K.mask (AtBad LibEntry)).withLib (@contractLib (K.mask (AtBad LibEntry)) rt tb e more entry_data)

end

public section

section
variable [Host] {G : List Directive} {b : Nat}

private theorem spot_at {l : Label} (hG : NativeRustcX64.Placed G b) (h : spotOk G l = true) : (spot G l).2 < G.length ∧ 0 < Host.layout.size (b + (spot G l).2) ∧ Kraken.label! l = Host.addrOf (b + (spot G l).2) := by
  unfold spotOk at h
  generalize hi : (spot G l).1 = i at h
  generalize hp : (spot G l).2 = p at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ : (((decide (i ≤ p) = true ∧ _) ∧ _) ∧ _) := by simpa only [Bool.and_eq_true] using h
  have h1 := of_decide_eq_true h1
  have hl : G[i]? = some (.label l) := by
    split at h2
    · next l' e => rw [e, beq_iff_eq.1 h2]
    · cases h2
  have same : ∀ n ≤ p - i, Host.addrOf (b + (i + n)) = Host.addrOf (b + i) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro hn
      have h5 := List.all_eq_true.1 h3 n (List.mem_range.2 (by omega))
      split at h5
      · next l' e => exact (addrOf_label (hG.1.getElem?_of e rfl)).trans (ih (by omega))
      · cases h5
  split at h4
  · next d hd =>
    refine ⟨(List.getElem?_eq_some_iff.1 hd).1, NativeRustcX64.Sym.instr_size_pos (hG.1.getElem?_of hd rfl), (hG.label hl).trans ?_⟩
    have := same (p - i) (Nat.le_refl _)
    rw [show i + (p - i) = p by omega] at this
    exact this.symm
  · cases h4

omit [Host] in
private theorem nodup_inj {α β : Type} {f : α → β} : ∀ {L : List α}, (L.map f).Nodup → ∀ {a b}, a ∈ L → b ∈ L → f a = f b → a = b
  | [], _, _, _, h, _, _ => nomatch h
  | x :: L, hn, a, b, ha, hb, e => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb') h1
    · exact absurd (e ▸ List.mem_map_of_mem ha') h1
    · exact nodup_inj h2 ha' hb' e

/-- **The library's functions are at different places** in a text that has them all. -/
theorem entries_differ (hG : NativeRustcX64.Placed G b) (h : spotsOk G = true) (f g : Fn) (e : Kraken.label! f.label = Kraken.label! g.label) : f = g := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have mem : ∀ f : Fn, f ∈ Fn.all := fun f ↦ by cases f <;> simp [Fn.all]
  obtain ⟨-, z1, e1⟩ := spot_at hG (List.all_eq_true.1 h1 f (mem f))
  obtain ⟨-, z2, e2⟩ := spot_at hG (List.all_eq_true.1 h1 g (mem g))
  have hp : (spot G f.label).2 = (spot G g.label).2 := by
    have := addr_unique z1 z2 (e1.symm.trans (e.trans e2))
    omega
  exact nodup_inj (of_decide_eq_true h2) (mem f) (mem g) hp

/-- **A function apart from this text holds no entry of the library.** -/
theorem entries_off (hG : NativeRustcX64.Placed G b) (h : spotsOk G = true) {F : List Directive} {k : Nat} (hF : NativeRustcX64.Placed F k) (ha : apart F G = true) {i : Nat} (hi : i < F.length) (hz : 0 < Host.layout.size (k + i)) : ¬ LibEntry (Host.addrOf (k + i)) := by
  rintro ⟨f, e⟩
  have mem : f ∈ Fn.all := by cases f <;> simp [Fn.all]
  obtain ⟨h1, z, e1⟩ := spot_at hG (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 f mem)
  exact off_of_apart hF hG ha h1 i hi (addr_unique hz z (e.trans e1))

omit [Host] in
/-- The text has each function's label. -/
theorem spot_label (h : spotsOk G = true) (f : Fn) : ∃ i : Nat, G[i]? = some (.label f.label) := by
  have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 f (by cases f <;> simp [Fn.all])
  unfold spotOk at h
  obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ : (((_ = true ∧ _) ∧ _) ∧ _) := by simpa only [Bool.and_eq_true] using h
  split at h
  · next l' e => exact ⟨_, e.trans (by rw [beq_iff_eq.1 h])⟩
  · cases h

/-- No function of the library is at a place of `G` from `j` to `j + n`. -/
@[expose] def spotsOff (G : List Directive) (j n : Nat) : Bool := Fn.all.all fun f ↦ decide ((spot G f.label).2 < j ∨ j + n ≤ (spot G f.label).2)

/-- **A part of this text with no function of the library holds no entry.** -/
theorem entries_off_part (hG : NativeRustcX64.Placed G b) (h : spotsOk G = true) {F : List Directive} {j : Nat} (ho : spotsOff G j F.length = true) {i : Nat} (hi : i < F.length) (hz : 0 < Host.layout.size (b + j + i)) :
    ¬ LibEntry (Host.addrOf (b + j + i)) := by
  rintro ⟨f, e⟩
  have mem : f ∈ Fn.all := by cases f <;> simp [Fn.all]
  obtain ⟨-, z, e1⟩ := spot_at hG (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 f mem)
  have h1 := addr_unique hz z (e.trans e1)
  have h2 := of_decide_eq_true (List.all_eq_true.1 ho f mem)
  omega

end

section
variable {K : Host} {rt : Runtime} {tb e : BitVec 64} {more : MachineState → MachineState → Prop}

theorem contract_labels : @instLabelsOfHost (contractHost K rt tb e more) = @instLabelsOfHost K := mask_inst

theorem contract_addrOf (k : Nat) : @Host.addrOf (contractHost K rt tb e more) k = @Host.addrOf K k := mask_addrOf k

/-- **A function that holds no entry of the library is placed there.** -/
theorem contract_placed {F : List Directive} {k : Nat} (h : @NativeRustcX64.Placed K F k) (hF : ∀ i < F.length, 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) (k + i) → ¬ @LibEntry (@instLabelsOfHost K) (@Host.addrOf K (k + i))) :
    @NativeRustcX64.Placed (contractHost K rt tb e more) F k := h.mask hF

/-- What is placed there is placed at the host with data at the entries. -/
theorem contract_unplaced {F : List Directive} {k : Nat} (h : @NativeRustcX64.Placed (contractHost K rt tb e more) F k) : @NativeRustcX64.Placed (K.mask (AtBad (@LibEntry (@instLabelsOfHost K)))) F k := h

theorem contract_entry {a : Int64} : (@Host.library (contractHost K rt tb e more)).entry a ↔ @LibEntry (@instLabelsOfHost K) a := by
  show @LibEntry (@instLabelsOfHost (K.mask (AtBad LibEntry))) a ↔ _
  rw [mask_inst]

theorem contract_meets : @Meets (contractHost K rt tb e more) rt tb e := @Meets.mk (contractHost K rt tb e more) _ _ _ (fun f ↦ ⟨f, rfl⟩) fun f _ _ h1 h2 ↦ h2.1.2 f h1

/-- **The library answers each call**, where its functions are at different places. `hmore`: of the answers that the contracts allow to a call, if there is one, one is in `more`. -/
theorem contract_answers (hne : ∀ f g : Fn, @Kraken.Labels.label! (@instLabelsOfHost K) f.label = @Kraken.Labels.label! (@instLabelsOfHost K) g.label → f = g) (hfree : ∀ (σ : RtState) d b, rt.Inv σ d → rt.Inv { σ with live := σ.live.erase b } d)
    (herr : ∀ σ d, rt.Inv σ d → ErrnoOwned σ d e) (hmore : ∀ s, (∃ t, @Allowed (@instLabelsOfHost K) rt tb e s t) → ∃ t, @Allowed (@instLabelsOfHost K) rt tb e s t ∧ more s t) (s : MachineState)
    (h : (@Host.library (contractHost K rt tb e more)).entry s.pc) : ∃ t, (@Host.library (contractHost K rt tb e more)).ans s t := by
  have h1 := hmore s (@allowed_exists (@instLabelsOfHost K) rt tb e hne hfree herr s (contract_entry.1 h))
  show ∃ t, @Allowed (@instLabelsOfHost (K.mask (AtBad LibEntry))) rt tb e s t ∧ more s t
  rw [mask_inst]
  exact h1

end

/-- A block of the witness's heap can go out of the list of the live ones. -/
theorem wrt_erase {S : Nat} (σ : RtState) (d : DataMem) (b : BitVec 64 × Nat) (h : (wrt S).Inv σ d) : (wrt S).Inv { σ with live := σ.live.erase b } d := by
  obtain ⟨n, h⟩ := h
  obtain ⟨hs, xs, v, w, hv, ⟨t1, t2, t3⟩, o⟩ := h.owns
  refine ⟨n, h.bump, h.lo, h.hi, h.al, h.ownBump, h.free, fun c hc ↦ h.live c (List.mem_of_mem_erase hc), hs, xs, v, w, hv, ⟨t1, t2, t3.imp_right ?_⟩, o⟩
  exact fun ⟨a1, a2, a3, a4, a5, c, k, b1, b2, b3, b4, b5, b6⟩ ↦ ⟨a1, a2, a3, a4, a5, c, k, b1, b2, b3, b4, fun hk ↦ ⟨(b5 hk).1, fun b hb ↦ (b5 hk).2 b (List.mem_of_mem_erase hb)⟩, b6⟩

/-- `errno` of the witness is in its memory. -/
theorem wrt_errno {S : Nat} (σ : RtState) (d : DataMem) (h : (wrt S).Inv σ d) : ErrnoOwned σ d bumpW := by
  obtain ⟨n, h⟩ := h
  exact ⟨fun i hi ↦ h.bump.1 i (by omega), by unfold NoWrap; decide, fun i hi ↦ h.ownBump i (by omega)⟩

/-- **With data in place of code the library is the same.** -/
theorem Meets.mask [K : Host] {rt : Runtime} {tb e : BitVec 64} (M : Meets rt tb e) {B : Int64 → Prop} : @Meets (K.mask (AtBad B)) rt tb e := by
  refine @Meets.mk (K.mask (AtBad B)) _ _ _ (fun f ↦ ?_) fun f s t h1 h2 ↦ ?_
  · rw [mask_inst]; exact M.entry f
  · rw [mask_inst] at h1 ⊢; exact M.ans f s t h1 h2

section
variable [Host] {rt : Runtime} {tb e : BitVec 64} {S : Nat}

/-- **A contract, from the answers.** -/
theorem Meets.spec (M : Meets rt tb e) (f : Fn) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : ∀ m, P m → ∀ t, f.Ok rt tb e m t → Ret Q m t) : Spec (Kraken.label! f.label) P Q := fun m hm ↦
  .step _ (Ret Q m) (fun _ ↦ .inl ⟨M.entry f, fun t ht ↦ h m hm t (M.ans f _ t rfl ht)⟩) fun _ h ↦ .done _ h

theorem Meets.memcpy (M : Meets rt tb e) : MemcpySpec rt S := M.spec .memcpy fun _ hm _ h ↦ h S hm
theorem Meets.memmove (M : Meets rt tb e) : MemmoveSpec rt S := M.spec .memmove fun _ hm _ h ↦ h S hm
theorem Meets.memset (M : Meets rt tb e) : MemsetSpec rt S := M.spec .memset fun _ hm _ h ↦ h S hm
theorem Meets.free (M : Meets rt tb e) : FreeSpec rt S := fun σ n ↦ M.spec .free fun _ hm _ h ↦ h S σ n hm
theorem Meets.tls (M : Meets rt tb e) : TlsGetAddrSpec rt S tb := fun σ ↦ M.spec .tls fun _ hm _ h ↦ h S σ hm
theorem Meets.errno (M : Meets rt tb e) : ErrnoLocationSpec rt S e := fun σ ↦ M.spec .errno fun _ hm _ h ↦ h S σ hm

theorem Meets.plt (M : Meets rt tb e) : PltJmp "__tls_get_addr" := fun m _ ↦
  .step _ (· = ⟨m, Kraken.label! "__tls_get_addr"⟩) (fun _ ↦ .inl ⟨M.entry .plt, fun t ht ↦ M.ans .plt _ t rfl ht⟩) fun _ h ↦ .done _ h

/-- **The allocator's answers**, where its functions are at different places. -/
theorem Meets.alloc (M : Meets rt tb e) (hne : ∀ f g : Fn, Kraken.label! f.label = Kraken.label! g.label → f = g) : AllocAnswers rt S where
  entries l hl := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact M.entry .malloc
    · exact M.entry .calloc
    · exact M.entry .realloc
    · exact M.entry .memalign
  apart l hl := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact fun h ↦ nomatch hne .malloc .memalign h
    · exact fun h ↦ nomatch hne .calloc .memalign h
    · exact fun h ↦ nomatch hne .realloc .memalign h
  malloc σ m hm _ t ht := M.ans .malloc _ t rfl ht S σ hm
  calloc σ m hm _ t ht := M.ans .calloc _ t rfl ht S σ hm
  realloc σ n0 m hm _ t ht := M.ans .realloc _ t rfl ht S σ n0 hm
  memalign σ m hm _ t ht := M.ans .memalign _ t rfl ht S σ hm

/-- **The library's answers are as the premise on the C library says** (`LibraryAnswers`), at a host where nothing is known from a failure. So this premise can hold. -/
theorem Meets.answers (M : Meets rt tb e) (hne : ∀ f g : Fn, Kraken.label! f.label = Kraken.label! g.label → f = g) (hR : Host.refuses) : LibraryAnswers rt S tb where
  alloc := M.alloc hne
  record := ⟨M.entry .cxa, fun σ m h1 h2 h3 _ t ht ↦ let ⟨a, b, ⟨c, d⟩, e⟩ := M.ans .cxa _ t rfl ht S σ ⟨h1, h2, h3⟩; .inl ⟨a, b, c, d, e⟩⟩
  cause _ _ _ _ := hR
  entries l hl := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact M.entry .memcpy
    · exact M.entry .memmove
    · exact M.entry .memset
    · exact M.entry .bcmp
    · exact M.entry .free
    · exact M.entry .syscall
    · exact M.entry .tls
    · exact M.entry .log10
  memcpy m hm _ t ht := M.ans .memcpy _ t rfl ht S hm
  memmove m hm _ t ht := M.ans .memmove _ t rfl ht S hm
  memset m hm _ t ht := M.ans .memset _ t rfl ht S hm
  bcmp m hm _ t ht := M.ans .bcmp _ t rfl ht S hm
  free σ n m hm _ t ht := M.ans .free _ t rfl ht S σ n hm
  wake m hm _ t ht := (M.ans .syscall _ t rfl ht).2 S hm
  tls σ m hm _ t ht := M.ans .tls _ t rfl ht S σ hm
  log10 m hm _ t ht := M.ans .log10 _ t rfl ht S hm.1

/-- **The allocator's contracts**, at a host where nothing is known from a failure. -/
theorem Meets.malloc (M : Meets rt tb e) (hR : Host.refuses) : MallocSpec rt S := fun σ ↦ M.spec .malloc fun _ hm _ h ↦
  let ⟨h1, h2, ⟨σ', a, b, c⟩, h3⟩ := h S σ hm; ⟨h1, h2, ⟨σ', a, b.imp_left fun b ↦ ⟨b.1, b.2.1, hR⟩, c⟩, h3⟩
theorem Meets.calloc (M : Meets rt tb e) (hR : Host.refuses) : CallocSpec rt S := fun σ ↦ M.spec .calloc fun _ hm _ h ↦
  let ⟨h1, h2, ⟨σ', ⟨a, b, c⟩, z⟩, h3⟩ := h S σ hm; ⟨h1, h2, ⟨σ', ⟨a, b.imp_left fun b ↦ ⟨b.1, b.2.1, hR⟩, c⟩, z⟩, h3⟩
theorem Meets.realloc (M : Meets rt tb e) (hR : Host.refuses) : ReallocSpec rt S := fun σ n0 ↦ M.spec .realloc fun _ hm _ h ↦
  let ⟨h1, h2, ⟨σ', b, c⟩, h3⟩ := h S σ n0 hm; ⟨h1, h2, ⟨σ', b.imp_left fun b ↦ ⟨b.1, b.2.1, b.2.2, hR⟩, c⟩, h3⟩
theorem Meets.memalign (M : Meets rt tb e) (hR : Host.refuses) : PosixMemalignSpec rt S := fun σ ↦ M.spec .memalign fun _ hm _ h ↦
  let ⟨h1, h2, ⟨σ', b, c⟩, h3⟩ := h S σ hm; ⟨h1, h2, ⟨σ', b.imp_right fun b ↦ ⟨b.1, b.2.1, b.2.2.1, hR⟩, c⟩, h3⟩

end

/-- The next state of an execution at an entry is an answer. -/
theorem trace_ans [Host] {r : Nat → MachineState} (hr : Trace r) {i : Nat} (h : Host.library.entry (r i).pc) : Host.library.ans (r i) (r (i + 1)) :=
  ((hr i).resolve_right fun h' ↦ h'.1 ⟨Host.library.ans (r i), .inl ⟨h, fun _ h ↦ h⟩⟩).2 _ (.inl ⟨h, fun _ h ↦ h⟩)

/-- **The random requests in an execution `r`**: each call returns in the next state, so it is at no address of `B` before, where no entry is in `B`. `K'` is the host of `r`, or the same with data at `B`. -/
theorem Meets.calls [K : Host] {rt : Runtime} {tb e : BitVec 64} {S : Nat} (M : Meets rt tb e) {r : Nat → MachineState} (hr : Trace r) {B : Int64 → Prop} (hB : ∀ a, B a → ¬ Host.library.entry a) :
    @HrkCallsWith (K.mask (AtBad B)) rt (CallOff B r) (fun _ _ _ _ ↦ True) S e seenE := by
  have M' : @Meets (K.mask (AtBad B)) rt tb e := M.mask
  have go : ∀ (f : Fn) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}, (∀ m, P m → ∀ t, @Fn.Ok (@instLabelsOfHost (K.mask (AtBad B))) rt tb e f m t → Ret Q m t) → @CallSpec (K.mask (AtBad B)) (CallOff B r) f.label P Q := by
    intro f P Q h m hm i hi
    have he : Host.library.entry (r i).pc := by rw [hi]; exact @Meets.entry (K.mask (AtBad B)) _ _ _ M' f
    refine .inl ⟨i + 1, Nat.lt_succ_self i, h m hm _ (by have h1 := trace_ans hr he; rw [hi] at h1; exact @Meets.ans (K.mask (AtBad B)) _ _ _ M' f _ _ rfl h1), fun l h1 h2 h3 ↦ ?_⟩
    obtain rfl : l = i := by omega
    exact hB _ h3 he
  exact @HrkCallsWith.mk (K.mask (AtBad B)) _ _ _ _ _ _ (@Meets.errno (K.mask (AtBad B)) _ _ _ _ M')
    (fun σ ↦ go .getrandom fun m hm t h ↦ let ⟨h1, h2, h3, h4⟩ := h S σ hm; ⟨h1, h2, (by let _ : Kraken.Labels := @instLabelsOfHost (K.mask (AtBad B)); exact h3.mono fun _ _ _ _ _ ↦ trivial), h4⟩)
    (fun σ ↦ go .syscall fun m hm t h ↦ let ⟨h1, h2, h3, h4⟩ := h.1 S σ hm; ⟨h1, h2, (by let _ : Kraken.Labels := @instLabelsOfHost (K.mask (AtBad B)); exact h3.mono fun _ _ _ _ _ ↦ trivial), h4⟩)
    (fun σ ↦ go .read fun m hm t h ↦ let ⟨h1, h2, h3, h4⟩ := h S σ hm; ⟨h1, h2, (by let _ : Kraken.Labels := @instLabelsOfHost (K.mask (AtBad B)); exact h3.mono fun _ _ _ _ _ ↦ trivial), h4⟩)
    fun σ ↦ go .open64 fun m hm t h ↦ let ⟨h1, h2, h3, h4⟩ := h S σ hm; ⟨h1, h2, (by let _ : Kraken.Labels := @instLabelsOfHost (K.mask (AtBad B)); exact h3.mono fun _ _ _ _ _ ↦ trivial), h4⟩

/-- **The random requests in an execution**, at its own host. -/
theorem Meets.callsOn [K : Host] {rt : Runtime} {tb e : BitVec 64} {S : Nat} (M : Meets rt tb e) {r : Nat → MachineState} (hr : Trace r) : HrkCallsOn r rt S e seenE := by
  have go : ∀ (f : Fn) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}, (∀ m, P m → ∀ t, f.Ok rt tb e m t → Ret Q m t) → CallSpec (CallThen r) f.label P Q := by
    intro f P Q h m hm i hi
    have he : Host.library.entry (r i).pc := by rw [hi]; exact M.entry f
    exact .inl ⟨i + 1, Nat.lt_succ_self i, h m hm _ (by have h1 := trace_ans hr he; rw [hi] at h1; exact M.ans f _ _ rfl h1)⟩
  exact ⟨M.errno, fun σ ↦ go .getrandom fun m hm t h ↦ let ⟨h1, h2, h3, h4⟩ := h S σ hm; ⟨h1, h2, h3.mono fun _ _ _ _ _ ↦ trivial, h4⟩,
    fun σ ↦ go .syscall fun m hm t h ↦ let ⟨h1, h2, h3, h4⟩ := h.1 S σ hm; ⟨h1, h2, h3.mono fun _ _ _ _ _ ↦ trivial, h4⟩,
    fun σ ↦ go .read fun m hm t h ↦ let ⟨h1, h2, h3, h4⟩ := h S σ hm; ⟨h1, h2, h3.mono fun _ _ _ _ _ ↦ trivial, h4⟩,
    fun σ ↦ go .open64 fun m hm t h ↦ let ⟨h1, h2, h3, h4⟩ := h S σ hm; ⟨h1, h2, h3.mono fun _ _ _ _ _ ↦ trivial, h4⟩⟩

end

end ProverAsm.Runtime.LibcWitness

#guard_axioms ProverAsm.Runtime.LibcWitness.contract_answers
#guard_axioms ProverAsm.Runtime.LibcWitness.Meets.calls
