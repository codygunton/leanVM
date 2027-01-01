import ProverX64V3Clmul.Runtime.Threads.Pool.Run
import ProverAsm.Runtime.TaskRegions

/-!
# The rely among a dispatch's threads: the pieces of the joint induction (threads, step 2)

A thread's rely (`relyR`, `relyC` at a site) asks that the moves of the others keep bytes of its view. A move changes
thread `i`'s view (memory under its buffer) only through memory: another thread's step writes memory only when it
drains (its view is memory then, before and after), a flush lands one entry of another buffer. So a byte `q` of `i`'s
view stays when the mover's step keeps `q` on its own view and the entries in the mover's buffer name no `q`:

- `foldl_apply_agree`: memories that agree at `q` agree there under the same entries;
- `keep_other`: a move that is not thread `i`'s step keeps a set `K` on its view, given that a step of another thread
  keeps `K` on that thread's view and `K` holds no byte the library keeps in it (a library call lands those at
  once), that another thread's buffer names no byte of `K` when it flushes, and that a flush of `i`'s own keeps `K`
  (a premise: a streaming entry may pass an older one on the same byte, `Ent.Pass`);
- `BufIn`, `bufIn_next`: the buffer clause, what a thread's buffer names, kept by every move given what its own
  steps add (`QuietAt`'s second half);
- `bufIn_foot`: for a thread in `drain` (`drain_safe_foot`'s `FootOn`), its buffer names only what it named at the
  entry or what `drain` may write (`WrAt`) at some step since.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (IS QuietAt)

/-! ## Memories that agree at a byte -/

theorem foldl_put_agree {q : BitVec 64} :
    ∀ (bs : List (BitVec 64 × Option UInt8)) {m m' : DataMem}, m.get? q = m'.get? q →
      (bs.foldl put m).get? q = (bs.foldl put m').get? q
  | [], _, _, h => h
  | x :: bs, m, m', h => by
    rw [List.foldl_cons, List.foldl_cons]
    refine foldl_put_agree bs ?_
    rw [get_put, get_put, h]

/-- Memories that agree at `q` agree there under the same entries. -/
theorem foldl_apply_agree {q : BitVec 64} (es : List Ent) {m m' : DataMem} (h : m.get? q = m'.get? q) :
    (es.foldl Ent.apply m).get? q = (es.foldl Ent.apply m').get? q := by
  rw [foldl_apply, foldl_apply]
  exact foldl_put_agree _ h

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

omit [Host] in
theorem view_eq [Host] (S : Sys MachineState DataMem Ent G) (i : Nat) :
    S.view (arch lib Call Spawn) i = ((S.buf i).flatten).foldl Ent.apply S.mem := rfl

/-! ## Another thread's move -/

/-- **A move that is not thread `i`'s step keeps `K` on `i`'s view**: a step of another thread keeps `K` on that
thread's view (memory changes only when it drains, and then its view is memory), another thread's flush lands an
entry that names no byte of `K`, and a flush of `i`'s own keeps `K` (`hself`). -/
theorem keep_other {i m : Nat} {t : Thr MachineState} (hi : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hn : ¬ IS r i m) {K : BitVec 64 → Prop}
    (hstep : r.who m ≠ i → Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) →
      Lift.Keeps K ((r.s m).view (arch lib Call Spawn) (r.who m)) ((r.s (m + 1)).view (arch lib Call Spawn) (r.who m)))
    (hlib : r.who m ≠ i → ∀ q, K q → ¬ Call.own (r.s (m + 1)).lib q)
    (hflush : r.who m ≠ i → ∀ e ∈ ((r.s m).buf (r.who m)).flatten, ∀ y ∈ e.bytes, ¬ K y.1)
    (hself : r.who m = i → Flush (arch lib Call Spawn) i (r.s m) (r.s (m + 1)) →
      Lift.Keeps K ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    Lift.Keeps K ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
  intro q hq
  rcases r.next m with hs | hfl | ⟨-, -, he⟩
  · have hw : r.who m ≠ i := fun h ↦ hn ⟨h, h ▸ hs⟩
    have hbi := (Lift.others_keep hs hw hi hr).2
    have hkq := hstep hw hs q hq
    rcases (step_bufs hs).2 with hmem | ⟨h0, h1⟩
    · rw [view_eq, view_eq, hbi]
      exact foldl_apply_agree _ (hmem q (hlib hw q hq))
    · rw [view_eq, view_eq, h0, h1] at hkq
      simp only [List.flatten_nil, List.foldl_nil] at hkq
      rw [view_eq, view_eq, hbi]
      exact foldl_apply_agree _ hkq
  · by_cases hw : r.who m = i
    · exact hself hw (hw ▸ hfl) q hq
    · obtain ⟨-, hoth, -, hcase⟩ := flush_split hfl
      have hbi := hoth i (Ne.symm hw)
      rcases hcase with ⟨hmem, -⟩ | ⟨A, e, B, hb, -, hmem, -⟩
      · rw [view_eq, view_eq, hbi, hmem]
      · rw [view_eq, view_eq, hbi, hmem]
        refine foldl_apply_agree _ (apply_get _ _ _ fun y hy hyq ↦ hflush hw e ?_ y hy (hyq ▸ hq))
        rw [hb]; simp
  · rw [he]

/-! ## Two claims write apart -/

omit [Host] in
/-- **Claims on no common task write apart**, the tasks' regions being disjoint (`TaskRegions.disjoint`). -/
theorem regionsW_apart {Reg : Nat → BitVec 64 → Prop} {n : Nat}
    (hd : ∀ t t', t < n → t' < n → t ≠ t' → ∀ p, Reg t p → ¬ Reg t' p) {c c' : Claim}
    (hap : ∀ t, c.start ≤ t → t < c.stop → ¬ (c'.start ≤ t ∧ t < c'.stop)) {p : BitVec 64}
    (h : regionsW Reg n c p) : ¬ regionsW Reg n c' p := by
  rintro ⟨t', h1', h2', ht'⟩
  obtain ⟨t, h1, h2, ht⟩ := h
  by_cases e : t = t'
  · subst e; exact hap t h1 h2 ⟨h1', h2'⟩
  · exact hd t t' ht.1 ht'.1 e p ht.2 ht'.2

/-- **The claims of two `lock xadd`s write apart**: the earlier's tasks within `[v₁, v₁ + b₁)` and the later's within
`[v₂, v₂ + b₂)`, the counter not falling between, take no task twice (`XaddAt.apart`), so their regions are apart. -/
theorem claims_apart {Reg : Nat → BitVec 64 → Prop} {n : Nat}
    (hd : ∀ t t', t < n → t' < n → t ≠ t' → ∀ p, Reg t p → ¬ Reg t' p) {i j m₁ m₂ v₁ b₁ v₂ b₂ : Nat}
    {ctr : BitVec 64} (h₁ : DrainWalk.XaddAt r i m₁ ctr v₁ b₁) (h₂ : DrainWalk.XaddAt r j m₂ ctr v₂ b₂)
    (hlt : m₁ < m₂) (hroom : v₁ + b₁ < 2 ^ 64)
    (hmono : ∀ m, m₁ < m → m < m₂ → wordOf (r.s m).mem ctr 8 ≤ wordOf (r.s (m + 1)).mem ctr 8)
    {c c' : Claim} (hc : v₁ ≤ c.start ∧ c.stop ≤ v₁ + b₁) (hc' : v₂ ≤ c'.start ∧ c'.stop ≤ v₂ + b₂)
    {p : BitVec 64} (h : regionsW Reg n c p) : ¬ regionsW Reg n c' p :=
  regionsW_apart hd (fun _ h1 h2 ⟨h3, h4⟩ ↦
    h₁.apart h₂ hlt hroom hmono ⟨Nat.le_trans hc.1 h1, Nat.lt_of_lt_of_le h2 hc.2⟩
      ⟨Nat.le_trans hc'.1 h3, Nat.lt_of_lt_of_le h4 hc'.2⟩) h

/-! ## The buffer clause -/

/-- **Every byte that an entry of thread `j`'s buffer at `m` names satisfies `B`.** -/
def BufIn (r : Run (arch lib Call Spawn)) (j m : Nat) (B : BitVec 64 → Prop) : Prop :=
  ∀ e ∈ ((r.s m).buf j).flatten, ∀ y ∈ e.bytes, B y.1

theorem BufIn.mono {j m : Nat} {B B' : BitVec 64 → Prop} (h : BufIn r j m B) (hB : ∀ q, B q → B' q) :
    BufIn r j m B' :=
  fun e he y hy ↦ hB _ (h e he y hy)

/-- **The buffer clause, kept by every move**, given that thread `j`'s own step adds only entries whose bytes
satisfy `B`. -/
theorem bufIn_next {j m : Nat} {B : BitVec 64 → Prop} (h : BufIn r j m B)
    (hj : IS r j m → ∀ e ∈ ((r.s (m + 1)).buf j).flatten, e ∈ ((r.s m).buf j).flatten ∨ ∀ y ∈ e.bytes, B y.1) :
    BufIn r j (m + 1) B := by
  intro e he y hy
  rcases r.next m with hs | hfl | ⟨-, -, hs⟩
  · by_cases hw : r.who m = j
    · rcases hj ⟨hw, hw ▸ hs⟩ e he with h' | h'
      · exact h e h' y hy
      · exact h' y hy
    · rcases (step_bufs hs).1 j (Ne.symm hw) with hb | hb <;> rw [hb] at he
      · exact h e he y hy
      · cases he
  · obtain ⟨-, hoth, -, hcase⟩ := flush_split hfl
    by_cases hw : r.who m = j
    · subst hw
      rcases hcase with ⟨-, hb⟩ | ⟨A, e', B', hb, hb', -, -⟩
      · rw [hb] at he; exact h e he y hy
      · rw [hb'] at he
        refine h e ?_ y hy
        rw [hb]
        rcases List.mem_append.1 he with he | he
        · exact List.mem_append_left _ he
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
    · rw [hoth j (Ne.symm hw)] at he; exact h e he y hy
  · rw [hs] at he; exact h e he y hy

/-- **A thread's buffer during `drain`**: it names only what it named at the entry `n` or what `drain` may write at
one of the thread's steps since (`drain_safe_foot`'s `FootOn`), and no byte of the counter: `drain` writes the
counter only by its `lock xadd`s (`hc`), which drain the buffer (`XaddAt.post`). -/
theorem bufIn_foot {j n : Nat} {x : MachineData} {Wc : Nat → Nat → BitVec 64 → Prop} {B : BitVec 64 → Prop}
    (hc : ∀ m' q, DrainWalk.WrAt r j n x Wc m' q → InRange (DrainWalk.ctrAt x) 8 q →
      ∃ v b, DrainWalk.XaddAt r j m' (DrainWalk.ctrAt x) v b)
    (h0 : BufIn r j n B) :
    ∀ e, DrainWalk.FootOn r j n x Wc n (n + e) →
      BufIn r j (n + e) fun q ↦ B q ∨
        ∃ m', n ≤ m' ∧ m' < n + e ∧ DrainWalk.WrAt r j n x Wc m' q ∧ ¬ InRange (DrainWalk.ctrAt x) 8 q
  | 0, _ => h0.mono fun _ h ↦ .inl h
  | e + 1, hf => by
    have ih := bufIn_foot hc h0 e fun k h1 h2 hk ↦ hf k h1 (by omega) hk
    refine bufIn_next (ih.mono fun q h ↦ h.imp id fun ⟨m', h1, h2, h3⟩ ↦ ⟨m', h1, by omega, h3⟩) fun hIS e' he' ↦ ?_
    refine ((hf (n + e) (by omega) (by omega) hIS).2 e' he').imp id fun h y hy ↦ .inr ⟨n + e, by omega, by omega, ?_⟩
    have hw : DrainWalk.WrAt r j n x Wc (n + e) y.1 := Classical.byContradiction (h y hy)
    refine ⟨hw, fun hcy ↦ ?_⟩
    obtain ⟨v, b, hx⟩ := hc _ _ hw hcy
    simp [hx.post] at he'

end

end ProverAsm.Threads.Pool
