import ProverAsm.Wave0.Cert.Global
import ProverAsm.Wave0.Cert.ElfCert
import ProverAsm.Wave0.Cert.Struct

/-!
# The pinned table lists on numbers: the theorems

- `eraseDups_eq`: `proverRodata`'s `eraseDups` from one pass over a search tree, with no comparison of pairs.
- `mem_key`: membership in a list of names by keys (`tableAlign`'s three lists).
- `all2_join`: a test over two lists in chunks.
- `rawKeys_eq`: the addresses and lengths of all sections from numbers (`foldF`: the folded tables' own lengths).
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

open Lean Meta Elab Command in
/-- `#kernel_eq n : a = b`: the theorem `n`, by the kernel's comparison of the two sides. -/
elab "#kernel_eq " n:ident " : " p:term : command => liftTermElabM do
  let ty ← Term.elabType p
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let some (α, a, _) := ty.eq? | throwError "an equation"
  let nm := (← getCurrNamespace) ++ n.getId
  let u ← getLevel α
  let decl := Declaration.thmDecl ⟨⟨nm, [], ty⟩, mkApp2 (mkConst ``Eq.refl [u]) α a, [nm]⟩
  let t0 ← IO.monoMsNow
  let opts ← getOptions
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none with
  | .ok env =>
    setEnv env
    logInfo m!"kernel: {nm} in {(← IO.monoMsNow) - t0} ms"
  | .error ex => throwError (ex.toMessageData opts)

/-! ## Chunks -/

section
variable {α β : Type} {p : α → β → Bool}

theorem all2_append : ∀ {a : List α} {b : List β} {a' : List α} {b' : List β}, all2 p a b = true → all2 p a' b' = true →
    all2 p (a ++ a') (b ++ b') = true
  | [], [], _, _, _, h => h
  | x :: a, y :: b, _, _, h, h' => by
    simp only [all2, Bool.and_eq_true] at h
    simp only [List.cons_append, all2, Bool.and_eq_true]
    exact ⟨h.1, all2_append h.2 h'⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h

/-- The test of the entries `a` to `a + n - 1`. -/
def chunk2 (p : α → β → Bool) (xs : List α) (ys : List β) (a n : Nat) : Bool :=
  all2 p ((xs.drop a).take n) ((ys.drop a).take n)

theorem all2_zero {xs : List α} {ys : List β} : all2 p (xs.take 0) (ys.take 0) = true := rfl

theorem all2_join {xs : List α} {ys : List β} {a n b : Nat} (h : all2 p (xs.take a) (ys.take a) = true)
    (hc : chunk2 p xs ys a n = true) (hb : a + n = b) : all2 p (xs.take b) (ys.take b) = true := by
  subst hb
  rw [List.take_add, List.take_add]
  exact all2_append h hc

theorem all2_done {xs : List α} {ys : List β} {a : Nat} (h : all2 p (xs.take a) (ys.take a) = true)
    (h1 : xs.length ≤ a) (h2 : ys.length ≤ a) : all2 p xs ys = true := by
  rwa [List.take_of_length_le h1, List.take_of_length_le h2] at h

theorem all2_mem : ∀ {xs : List α} {ys : List β}, all2 p xs ys = true → ∀ x ∈ xs, ∃ y, p x y = true
  | [], [], _, _, hx => absurd hx List.not_mem_nil
  | x :: xs, y :: ys, h, z, hz => by
    simp only [all2, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, h.1⟩
    · exact all2_mem h.2 z hz
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

end

/-! ## `eraseDups` -/

abbrev Ro := Label × List UInt8

def bytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.toNat b.toNat && bytesEq as bs
  | _, _ => false

theorem bytesEq_eq : ∀ {a b : List UInt8}, bytesEq a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [bytesEq, Bool.and_eq_true] at h
    rw [UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h.1), bytesEq_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def roEq (a b : Ro) : Bool := Nat.beq (labelKey a.1) (labelKey b.1) && bytesEq a.2 b.2

theorem roEq_eq {a b : Ro} (h : roEq a b = true) : a = b := by
  rw [roEq, Bool.and_eq_true] at h
  exact Prod.ext (labelKey_inj (Nat.eq_of_beq_eq_true h.1)) (bytesEq_eq h.2)

/-- `out` is the list `as` after the first `k` of `out`, each repeated entry left out: the tree has each name's index in
`out`. -/
def ddOk (T : KTree) (out : List Ro) : Nat → List Ro → Bool
  | k, [] => Nat.beq k out.length
  | k, a :: as =>
    match T.get (labelKey a.1) with
    | none => false
    | some (i, _) => (match out[i]? with
        | some b => roEq a b
        | none => false) && Nat.ble i k && ddOk T out (bif Nat.beq i k then k + 1 else k) as

theorem dd_loop {T : KTree} {out : List Ro} : ∀ {as : List Ro} {k : Nat}, ddOk T out k as = true →
    (∀ j < k, ∀ b, out[j]? = some b → ∃ x, T.get (labelKey b.1) = some (j, x)) →
    List.eraseDupsBy.loop (fun a b => a == b) as (out.take k).reverse = out
  | [], k, h, _ => by
    simp only [ddOk] at h
    rw [Nat.eq_of_beq_eq_true h, List.take_length, List.eraseDupsBy.loop, List.reverse_reverse]
  | a :: as, k, h, inv => by
    unfold ddOk at h
    split at h
    · cases h
    rename_i i x hT
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    split at h1
    swap
    · cases h1
    rename_i b hb
    obtain rfl := roEq_eq h1
    rw [Nat.ble_eq] at h2
    rw [List.eraseDupsBy.loop]
    cases e : Nat.beq i k with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true e
      rw [e] at h3
      have hno : ((out.take i).reverse.any fun b => a == b) = false := by
        rw [List.any_eq_false]
        intro c hc hac
        obtain rfl := eq_of_beq hac
        rw [List.mem_reverse] at hc
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        rw [List.length_take] at hj
        rw [List.getElem_take] at hcj
        obtain ⟨y, hy⟩ := inv j (by omega) a (by rw [← hcj]; exact List.getElem?_eq_getElem (by omega))
        rw [hT] at hy
        simp only [Option.some.injEq, Prod.mk.injEq] at hy
        omega
      rw [hno]
      dsimp only
      have ht : out.take (i + 1) = out.take i ++ [a] := by rw [List.take_add_one, hb]; rfl
      have := dd_loop h3 (fun j hj c hc => ?_)
      · simp only [Bool.cond_true] at this
        rw [ht, List.reverse_append] at this
        exact this
      · simp only [Bool.cond_true] at hj
        rcases Nat.lt_or_ge j i with hj' | hj'
        · exact inv j hj' c hc
        · obtain rfl : j = i := by omega
          rw [hb] at hc
          cases hc
          exact ⟨x, hT⟩
    | false =>
      rw [e] at h3
      have hlt : i < k := by
        have : i ≠ k := fun e' => by rw [e', Nat.beq_refl] at e; cases e
        omega
      have hyes : ((out.take k).reverse.any fun b => a == b) = true := by
        rw [List.any_eq_true]
        refine ⟨a, List.mem_reverse.mpr (List.mem_iff_getElem?.mpr ⟨i, ?_⟩), by simp⟩
        rw [List.getElem?_take, ite_eq_left hlt, hb]
      rw [hyes]
      dsimp only
      exact dd_loop h3 inv

theorem eraseDups_eq {T : KTree} {raw out : List Ro} (h : ddOk T out 0 raw = true) : raw.eraseDups = out :=
  dd_loop h fun j hj => absurd hj (Nat.not_lt_zero j)

/-- The entries of `xs` that `ms` marks. -/
def pickM {α : Type} : List Bool → List α → List α
  | true :: ms, x :: xs => x :: pickM ms xs
  | false :: ms, _ :: xs => pickM ms xs
  | _, _ => []

/-! ## Membership by keys -/

theorem mem_key {l : Label} {L : List Label} {K : List Nat} (h : L.map labelKey = K) : l ∈ L ↔ labelKey l ∈ K := by
  subst h
  rw [List.mem_map]
  exact ⟨fun hl => ⟨l, hl, rfl⟩, fun ⟨m, hm, e⟩ => labelKey_inj e ▸ hm⟩

def elemK (k : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => bif Nat.beq k x then true else elemK k xs

theorem elemK_iff {k : Nat} : ∀ {xs : List Nat}, elemK k xs = true ↔ k ∈ xs
  | [] => by simp [elemK]
  | x :: xs => by
    rw [elemK, List.mem_cons, ← elemK_iff (xs := xs)]
    cases e : Nat.beq k x with
    | true => simp [Nat.eq_of_beq_eq_true e]
    | false =>
      have : k ≠ x := fun h => by rw [h, Nat.beq_refl] at e; cases e
      simp [this]

/-! ## The sections' addresses -/

/-- `runK` of each table from the index `j`. -/
def foldF (ks : List (Nat × Nat)) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | j, k :: r => (k.1, runK ks j) :: foldF ks (j + 1) r

theorem fold_keys (ts : List Tab) : ∀ (us : List Tab) (j : Nat),
    ((us.mapIdx fun i t => x64RodataFlatSec t.1.1 (x64RodataRun ts (j + i)) t.2).map keyOf) =
      foldF (ts.map tabKey) j (us.map tabKey)
  | [], _ => rfl
  | u :: us, j => by
    have ih := fold_keys ts us (j + 1)
    rw [List.mapIdx_cons, List.map_cons, List.map_cons, foldF, ← ih]
    congr 1
    · exact Prod.ext rfl (run_length ts j)
    · congr 1
      congr 1
      funext i t
      rw [show j + (i + 1) = j + 1 + i by omega]

theorem foldF_append (ks : List (Nat × Nat)) : ∀ (a b : List (Nat × Nat)) (j : Nat),
    foldF ks j (a ++ b) = foldF ks j a ++ foldF ks (j + a.length) b
  | [], _, _ => rfl
  | x :: a, b, j => by
    rw [List.cons_append, foldF, foldF_append ks a b (j + 1), List.length_cons, foldF, List.cons_append,
      show j + 1 + a.length = j + (a.length + 1) by omega]

theorem rawKeys_eq {spec : X64ElfSpec} {lay : X64ElfLayout} (hf : lay.rodataFold = true) :
    (lay.rawSections spec).map keyOf =
      ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).map (fun x => (x.1.2, x.2.foldl (· + ·) 0)) ++
      (foldF ((spec.rodataSecs.zip lay.rodataAddrs).map tabKey) 0 ((spec.rodataSecs.zip lay.rodataAddrs).map tabKey) ++
      (lay.gotAddrs.map (fun x => (x.2, 8)) ++
      ((spec.relroSecs.zip lay.relroAddrs).map (fun x => (x.2, sizeOf x.1.2)) ++
      ((spec.dataSecs.zip lay.dataAddrs).map (fun x => (x.2, sizeOf x.1.2)) ++
      lay.dtpoffAddrs.map (fun x => (x.2, 0)))))) := by
  have hro : (lay.rodataSections spec).map keyOf =
      foldF ((spec.rodataSecs.zip lay.rodataAddrs).map tabKey) 0 ((spec.rodataSecs.zip lay.rodataAddrs).map tabKey) := by
    unfold X64ElfLayout.rodataSections x64RodataFoldSecs
    rw [hf, ite_eq_left rfl]
    have := fold_keys (spec.rodataSecs.zip lay.rodataAddrs) (spec.rodataSecs.zip lay.rodataAddrs) 0
    simpa only [Nat.zero_add] using this
  unfold X64ElfLayout.rawSections
  simp only [List.map_append, List.map_map, hro]
  rfl

/-- The number of directives, from the parts. -/
theorem dirs_eq {spec : X64ElfSpec} {lay : X64ElfLayout} : dirsOf (lay.rawSections spec) =
    (((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).map fun x => x.1.1.2.length + 1).sum +
      (3 * (lay.rodataSections spec).length + (3 * lay.gotAddrs.length +
        (((spec.relroSecs.zip lay.relroAddrs).map fun x => x.1.2.length + 2).sum +
          (((spec.dataSecs.zip lay.dataAddrs).map fun x => x.1.2.length + 2).sum + 2 * lay.dtpoffAddrs.length)))) := by
  have hro : ∀ (l : List Sec), (∀ s ∈ l, s.dirSizes.length = 2) →
      (l.map fun s => s.dirSizes.length + 1).sum = 3 * l.length := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons s l ih =>
      intro h
      rw [List.map_cons, List.sum_cons, h s List.mem_cons_self, ih fun s hs => h s (List.mem_cons_of_mem _ hs),
        List.length_cons]
      omega
  have h1 : ∀ s ∈ lay.rodataSections spec, s.dirSizes.length = 2 := by
    intro s hs
    unfold X64ElfLayout.rodataSections at hs
    split at hs
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hs
      rfl
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      rfl
  have hc : ∀ (l : List (Label × Nat)) (f : Label × Nat → Sec) (c : Nat), (∀ x, (f x).dirSizes.length + 1 = c) →
      ((l.map f).map fun s => s.dirSizes.length + 1).sum = c * l.length := by
    intro l f c h
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, h, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
  unfold dirsOf X64ElfLayout.rawSections
  simp only [List.map_append, List.sum_append, hro _ h1, hc _ (fun x => x64GotFlatSec x.1 x.2) 3 fun _ => rfl,
    hc _ (fun x => x64DtpoffFlatSec x.1 x.2) 2 fun _ => rfl]
  simp only [List.map_map, Function.comp_def, x64CodeFlatSec, instrSizeList_length, x64RelroFlatSec, List.length_cons,
    List.length_map]

end Wave0.Cert
