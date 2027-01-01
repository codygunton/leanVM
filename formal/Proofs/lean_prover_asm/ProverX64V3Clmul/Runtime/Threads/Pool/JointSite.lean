import ProverX64V3Clmul.Runtime.Threads.Pool.Counter
import ProverX64V3Clmul.Runtime.Threads.Site.Generic

/-!
# A dispatch's threads at a site: their footprints apart (threads, step 2)

The threads `j` of one dispatch run `drain` on one job (`Site/Generic.lean`'s names), each with its own `drain` frame
data `X j`, worker number `wk j`, `WORKER_ID` cell `cell j`, and the stack budget `S`, all on one counter `ctr`.
`DispLay` is their layout: each thread's own stack apart from every other's kept bytes (`KR`), the counter apart
from every thread's `KR` and from the job's claim bytes, claim bytes apart from what every thread keeps and from
every stack, and claims on disjoint task ranges apart.

- `KC i m`: what thread `i` needs kept at the move `m`: its `KR`, and the bytes of each claim it made before `m`
  (`relyC`'s agreement);
- `xadd_disjoint`: the `lock xadd`s of two threads take disjoint task ranges, the counter not falling;
- `wrAt_apart`: what another thread in `drain` may write (`WrAt`) is apart from `KC i m`;
- `rdAt_apart`: what another thread in `drain` may read (`RdAt`) is apart from what thread `i`'s claim's library
  calls write (`siteW`), `Atomic`'s premise `NoReadOn`;
- `site_keeps`: the joint induction at the site, with the counter not falling and not wrapping (`CtrUp`, from
  `ctrUp_of`) as a fact of the moves before each moment.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk
open ProverAsm.Threads.Lift (IS)

/-- **The layout of a dispatch's threads at a site.** -/
structure DispLay [Kraken.Labels] (X : Nat → MachineData) (job : Job) (J R : BitVec 64 → Prop)
    (W : Claim → BitVec 64 → Prop) (cell : Nat → BitVec 64) (S : Nat) (ctr : BitVec 64) : Prop where
  ctrX : ∀ j, ctrAt (X j) = ctr
  geo : ∀ j, ProverAsm.Runtime.DrainWalk.Geo (X j)
  ownKR : ∀ i j, i ≠ j → ∀ q, Own (X j) S q → ¬ KR (X i) job R (cell i) S q
  ctrKR : ∀ i q, InRange ctr 8 q → ¬ KR (X i) job R (cell i) S q
  wKR : ∀ i c q, W c q → ¬ KR (X i) job R (cell i) S q
  ownW : ∀ j c q, Own (X j) S q → ¬ W c q
  ctrW : ∀ c q, W c q → ¬ InRange ctr 8 q
  ctrOwn : ∀ j q, InRange ctr 8 q → ¬ Own (X j) S q
  wTasks : ∀ c c' q, W c q → W c' q → ∃ t, c.start ≤ t ∧ t < c.stop ∧ c'.start ≤ t ∧ t < c'.stop

/-- **`DispLay.wTasks` for a job whose claims write their tasks' regions** (`regionsW`, `replicate` and
`step_sums`), the regions of two tasks disjoint (`TaskRegions.disjoint`): a byte two claims write lies in a task
of both. -/
theorem regionsW_common {Reg : Nat → BitVec 64 → Prop} {n : Nat}
    (hd : ∀ t t', t < n → t' < n → t ≠ t' → ∀ p, Reg t p → ¬ Reg t' p) {c c' : Claim} {q : BitVec 64}
    (h : regionsW Reg n c q) (h' : regionsW Reg n c' q) :
    ∃ t, c.start ≤ t ∧ t < c.stop ∧ c'.start ≤ t ∧ t < c'.stop := by
  obtain ⟨t, h1, h2, ht⟩ := h
  obtain ⟨t', h1', h2', ht'⟩ := h'
  by_cases e : t = t'
  · subst e; exact ⟨t, h1, h2, h1', h2'⟩
  · exact absurd ht'.2 (hd t t' ht.1 ht'.1 e q ht.2)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **What thread `i`, in `drain` since `n`, needs kept at the move `m`**: its `KR`, and the bytes of each claim it
made before `m`. -/
def KC (r : Run (arch lib Call Spawn)) (i n : Nat) (x : MachineData) (job : Job) (R : BitVec 64 → Prop)
    (W : Claim → BitVec 64 → Prop) (cell : BitVec 64) (S wk m : Nat) (q : BitVec 64) : Prop :=
  KR x job R cell S q ∨ ∃ m₀ v b w, n ≤ m₀ ∧ m₀ < m ∧ XaddAt r i m₀ (ctrAt x) v b ∧ w ≤ v + b ∧
    W (clOf v w wk) q

/-- **Two threads' `lock xadd`s take disjoint task ranges**, the counter not falling between. -/
theorem xadd_disjoint {ctr : BitVec 64} {a b : Nat} (hc : CtrUp r ctr a b) {i j m₁ m₂ v₁ b₁ v₂ b₂ : Nat}
    (hij : i ≠ j) (h₁ : XaddAt r i m₁ ctr v₁ b₁) (h₂ : XaddAt r j m₂ ctr v₂ b₂) (ha₁ : a ≤ m₁) (hb₁ : m₁ < b)
    (ha₂ : a ≤ m₂) (hb₂ : m₂ < b) {t : Nat} (ht : v₁ ≤ t ∧ t < v₁ + b₁) : ¬ (v₂ ≤ t ∧ t < v₂ + b₂) := by
  rcases Nat.lt_trichotomy m₁ m₂ with h | rfl | h
  · exact h₁.apart h₂ h (hc.room i m₁ v₁ b₁ ha₁ hb₁ h₁) (fun m h1 h2 ↦ hc.mono m (by omega) (by omega)) ht
  · exact absurd (h₁.is.1.symm.trans h₂.is.1) hij
  · exact fun ht' ↦ h₂.apart h₁ h (hc.room j m₂ v₂ b₂ ha₂ hb₂ h₂) (fun m h1 h2 ↦ hc.mono m (by omega) (by omega))
      ht' ht

variable {X : Nat → MachineData} {job : Job} {J R : BitVec 64 → Prop}
  {W : Claim → BitVec 64 → Prop} {cell : Nat → BitVec 64} {S : Nat} {ctr : BitVec 64} {wk : Nat → Nat}

/-- Claims of two threads, made in a window where the counter does not fall, write apart. -/
theorem claims_disjoint (hl : DispLay X job J R W cell S ctr) {a b : Nat} (hc : CtrUp r ctr a b)
    {i j m₁ m₂ v₁ b₁ w₁ v₂ b₂ w₂ : Nat} (hij : i ≠ j) (h₁ : XaddAt r i m₁ ctr v₁ b₁)
    (h₂ : XaddAt r j m₂ ctr v₂ b₂) (ha₁ : a ≤ m₁) (hb₁ : m₁ < b) (ha₂ : a ≤ m₂) (hb₂ : m₂ < b)
    (hw₁ : w₁ ≤ v₁ + b₁) (hw₂ : w₂ ≤ v₂ + b₂) {k₁ k₂ : Nat} {q : BitVec 64} (hq₁ : W (clOf v₁ w₁ k₁) q) :
    ¬ W (clOf v₂ w₂ k₂) q := fun hq₂ ↦ by
  obtain ⟨t, t1, t2, t3, t4⟩ := hl.wTasks _ _ q hq₁ hq₂
  exact xadd_disjoint hc hij h₁ h₂ ha₁ hb₁ ha₂ hb₂ ⟨t1, by simp only [clOf] at t2; omega⟩
    ⟨t3, by simp only [clOf] at t4; omega⟩

/-- **What another thread in `drain` may write is apart from what thread `i` needs kept**: its frame (its own
stack), the counter, and its claims' bytes and stack (`siteW`), against `i`'s `KR` and `i`'s claims made in the
window. -/
theorem wrAt_apart (hl : DispLay X job J R W cell S ctr) {a b : Nat} (hc : CtrUp r ctr a b) {i j n n' m m' : Nat}
    (hij : i ≠ j) (hn : a ≤ n) (hn' : a ≤ n') (hm : m ≤ b) (hm' : m' ≤ m) {q : BitVec 64}
    (hw : WrAt r j n' (X j) (siteW (X j) W S (wk j)) m' q) :
    ¬ KC r i n (X i) job R W (cell i) S (wk i) m q := by
  rintro (hK | ⟨m₀, v, b₀, w, h1, h2, hx, hwb, hW⟩)
  · rcases hw with hf | ⟨hc', -⟩ | ⟨m₁, v', b', w', -, -, -, -, hs | ho⟩
    · exact hl.ownKR i j hij q (own_fr (hl.geo j) hf) hK
    · exact hl.ctrKR i q (hl.ctrX j ▸ hc') hK
    · exact hl.wKR i _ q hs hK
    · exact hl.ownKR i j hij q ho hK
  · rcases hw with hf | ⟨hc', -⟩ | ⟨m₁, v', b', w', g1, g2, gx, gwb, hs | ho⟩
    · exact hl.ownW j _ q (own_fr (hl.geo j) hf) hW
    · exact hl.ctrW _ q hW (hl.ctrX j ▸ hc')
    · rw [hl.ctrX i] at hx; rw [hl.ctrX j] at gx
      exact claims_disjoint hl hc hij hx gx (by omega) (by omega) (by omega) (by omega) hwb gwb hW hs
    · exact hl.ownW j _ q ho hW

/-- **What another thread in `drain` may read is apart from what thread `i`'s claim's library calls write**
(`siteW`, the claim's bytes and `i`'s stack), the claim made in the window. -/
theorem rdAt_apart (hl : DispLay X job J R W cell S ctr) {a b : Nat}
    (hc : CtrUp r ctr a b) {i j n' m m₀ v b₀ w : Nat} (hij : i ≠ j) (hn' : a ≤ n') (hm : m ≤ b)
    (ha₀ : a ≤ m₀) (hb₀ : m₀ < b) (hx : XaddAt r i m₀ ctr v b₀) (hwb : w ≤ v + b₀) {q : BitVec 64}
    (hrd : RdAt r j n' (X j) job (siteRd (X j) R W S (wk j)) m q) :
    ¬ siteW (X i) W S (wk i) v w q := by
  have hKj : KR (X j) job R (cell j) S q → ¬ siteW (X i) W S (wk i) v w q := fun hK hs ↦
    hs.elim (fun h ↦ hl.wKR j _ q h hK) fun h ↦ hl.ownKR j i (Ne.symm hij) q h hK
  rcases hrd with (hkd | hc') | ⟨m₁, v', b', w', h1, h2, gx, gwb, hR | hs | ho⟩
  · exact hKj (.inl hkd)
  · rw [hl.ctrX j] at hc'
    rintro (h | h)
    · exact hl.ctrW _ q h hc'
    · exact hl.ctrOwn i q hc' h
  · exact hKj (.inr (.inl hR))
  · rintro (h | h)
    · rw [hl.ctrX j] at gx
      exact claims_disjoint hl hc (Ne.symm hij) gx hx (by omega) (by omega) ha₀ hb₀ gwb hwb hs h
    · exact hl.ownW i _ q h hs
  · exact hKj (.inr (.inr (.inl ho)))

/-- **What thread `j`, in `drain` since `n`, may have in its buffer or write at the move `m`**: what its buffer held
at the entry (`B`), what `drain` may write (`WrAt`) at its step at `m`, or what it may have written at a step of it
since, apart from the counter (`foot_in_drain`). -/
def WrD (r : Run (arch lib Call Spawn)) (j n : Nat) (x : MachineData) (W : Claim → BitVec 64 → Prop) (S wk : Nat)
    (B : BitVec 64 → Prop) (m : Nat) (q : BitVec 64) : Prop :=
  B q ∨ WrAt r j n x (siteW x W S wk) m q ∨
    ∃ m', n ≤ m' ∧ m' < m ∧ WrAt r j n x (siteW x W S wk) m' q ∧ ¬ InRange (ctrAt x) 8 q

/-- **`drain` at the site writes the counter only by its `lock xadd`s**: its frame and its claims' bytes (`siteW`)
are apart from it. -/
theorem wrAt_ctr (hl : DispLay X job J R W cell S ctr) {j n m : Nat} {q : BitVec 64}
    (hw : WrAt r j n (X j) (siteW (X j) W S (wk j)) m q) (hq : InRange (ctrAt (X j)) 8 q) :
    ∃ v b, XaddAt r j m (ctrAt (X j)) v b := by
  rcases hw with hf | ⟨-, hx⟩ | ⟨_, _, _, _, -, -, -, -, hs | ho⟩
  · exact absurd hq (frame_not_ctr (hl.geo j) hf)
  · exact hx
  · exact absurd (hl.ctrX j ▸ hq) (hl.ctrW _ q hs)
  · exact absurd ho (hl.ctrOwn j q (hl.ctrX j ▸ hq))

theorem FootAt.mono {j m : Nat} {Wr Wr' Rd Rd' : BitVec 64 → Prop} (h : FootAt r j m Wr Rd)
    (hW : ∀ q, Wr q → Wr' q) (hR : ∀ q, Rd q → Rd' q) : FootAt r j m Wr' Rd' where
  wr hIS := DrainWalk.quietAt_anti r j (fun q hq hw ↦ hq (hW q hw)) (h.wr hIS)
  rd hIS t ht q hq := hR q (h.rd hIS t ht q hq)
  buf := h.buf.mono hW

/-- **The bytes that thread `i`'s claims made in `drain` since `n`, before `m`, may write** (`siteW` of each): the
other threads must not read them at `m`. They lie in `KC` (`sw_kc`). -/
def SW (r : Run (arch lib Call Spawn)) (i n : Nat) (x : MachineData) (W : Claim → BitVec 64 → Prop) (S wk m : Nat)
    (q : BitVec 64) : Prop :=
  ∃ m₀ v b w, n ≤ m₀ ∧ m₀ < m ∧ XaddAt r i m₀ (ctrAt x) v b ∧ w ≤ v + b ∧ siteW x W S wk v w q

theorem sw_kc {i n m wk' : Nat} {x : MachineData} {cell' : BitVec 64} {q : BitVec 64}
    (h : SW r i n x W S wk' m q) : KC r i n x job R W cell' S wk' m q := by
  obtain ⟨m₀, v, b₀, w, h1, h2, hx, hwb, hW | ho⟩ := h
  · exact .inr ⟨m₀, v, b₀, w, h1, h2, hx, hwb, hW⟩
  · exact .inl (.inr (.inr (.inl ho)))

/-- **No other thread reads at `m` what thread `i`'s claims made before `m` may write** (`SW`). -/
def NoRd (r : Run (arch lib Call Spawn)) (i n : Nat) (x : MachineData) (W : Claim → BitVec 64 → Prop) (S wk m : Nat) :
    Prop :=
  r.who m ≠ i → ∀ t', (r.s m).thr (r.who m) = some t' → Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) →
    ∀ q, SW r i n x W S wk m q → ¬ Reads lib Call t'.tb (r.s m).lib t'.st ((r.s m).view (arch lib Call Spawn) (r.who m)) q

/-- **`NoReadOn` of a claim from `NoRd`** at the moves after its `lock xadd`. -/
theorem noReadOn_of_noRd {i n m₀ v b₀ w M : Nat} {x : MachineData} {wk' : Nat} {F : BitVec 64 → Prop}
    (hn : n ≤ m₀) (hx : XaddAt r i m₀ (ctrAt x) v b₀) (hwb : w ≤ v + b₀)
    (h : ∀ k, m₀ < k → k < M → ¬ IS r i k → NoRd r i n x W S wk' k) :
    Lift.NoReadOn r i F (siteW x W S wk' v w) n (m₀ + 1) M := fun k h1 h2 hn' _ t' ht' hst q hq ↦ by
  have hw : r.who k ≠ i := fun e ↦ hn' ⟨e, e ▸ hst⟩
  exact h k (by omega) h2 hn' hw t' ht' hst q ⟨m₀, v, b₀, w, hn, by omega, hx, hwb, hq⟩

/-- **The joint rely of a dispatch's threads at a site.** `In j m`: thread `j` is in `drain` at the move `m`;
`Kp i m` (`In` and after): thread `i` needs `KC i m` (its `KR` and its claims' bytes) kept at `m`, and `SW i m` not
read (`NoRd`). Given

- `hA`: a thread in `drain` with that rely up to `M` writes within `WrD` and reads within `RdAt` up to `M` (from
  `drain_safe_rd` and `foot_in_drain`), and of its `lock xadd`s only the last starts past the tasks (`XOn`);
- `hC`, `hCo`, `hCr`: a thread out of `drain` writes within some `Wo` apart from every `KC` and reads within some
  `Ro` apart from every `SW`;
- `hB0`: what a thread's buffer held at its entry is apart from every other thread's `KC`;
- `hlib`: `KC` holds no byte the library keeps on a mover's view (a flush of `i`'s own keeps its view: `self_keeps`,
  from `h0`, one value per byte in each group of the start's buffers);
- the layout (`DispLay`);
- the counter: at most `job.tasks` at the window's start `a` (`hc0`), room for `T + 2` batches past the tasks
  (`hroom`), the threads in `drain` below `T` (`hInT`), named by no buffer at a thread's entry (`hBc`) and by no
  write out of `drain` (`hCc`), and no byte the library keeps (`hlc`);

the counter does not fall or wrap in the window (`CtrUp`, by `ctrUp_of`), each thread `i` has that rely at each
move of `Kp i` not its step, and every thread is within its footprint at every move: `WrD` and `RdAt` in `drain`,
`Wo` and `Ro` out of it. -/
theorem site_keeps (hl : DispLay X job J R W cell S ctr) {a b T : Nat}
    (hc0 : wordOf (r.s a).mem ctr 8 ≤ job.tasks) (hroom : job.tasks + 4096 * (T + 2) ≤ 2 ^ 64)
    {In Kp : Nat → Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop}
    {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (hInKp : ∀ j m, In j m → Kp j m)
    (hKp : ∀ j m, Kp j m → a ≤ n j ∧ n j ≤ m ∧ m < b)
    (hInT : ∀ j m, In j m → j < T)
    (hrun : ∀ i m, Kp i m → ∃ t, (r.s m).thr i = some t ∧ t.mode = .run)
    (hA : ∀ j M, (∀ m, m < M → In j m → ¬ IS r j m →
        Lift.Keeps (KC r j (n j) (X j) job R W (cell j) S (wk j) m)
          ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j) ∧
        NoRd r j (n j) (X j) W S (wk j) m) →
      ∀ m, m < M → In j m →
        FootAt r j m (WrD r j (n j) (X j) W S (wk j) (B j) m) (RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m) ∧
        XOn r j (X j) job (n j) (m + 1))
    (hC : ∀ j m, ¬ In j m → FootAt r j m (Wo j m) (Ro j m))
    (hCo : ∀ i j m, Kp i m → ¬ In j m → j ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, Kp i m → ¬ In j m → j ≠ i → ∀ q, SW r i (n i) (X i) W S (wk i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, Kp i m → In j m → j ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ B j q)
    (hBc : ∀ j q, B j q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, ¬ In j m → ∀ q, InRange ctr 8 q → ¬ Wo j m q)
    (hlib : ∀ i m, Kp i m → r.who m ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hlc : ∀ m q, InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q)
    (h0 : BufsOk (r.s 0)) :
    CtrUp r ctr a b ∧
    (∀ i m, Kp i m → ¬ IS r i m →
      Lift.Keeps (KC r i (n i) (X i) job R W (cell i) S (wk i) m)
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
      NoRd r i (n i) (X i) W S (wk i) m) ∧
    ∀ j m, FootAt r j m (fun q ↦ (In j m ∧ WrD r j (n j) (X j) W S (wk j) (B j) m q) ∨ (¬ In j m ∧ Wo j m q))
      (fun q ↦ (In j m ∧ RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m q) ∨ (¬ In j m ∧ Ro j m q)) := by
  let Wr : Nat → Nat → BitVec 64 → Prop := fun j m q ↦
    (In j m ∧ WrD r j (n j) (X j) W S (wk j) (B j) m q) ∨ (¬ In j m ∧ Wo j m q)
  let Rd : Nat → Nat → BitVec 64 → Prop := fun j m q ↦
    (In j m ∧ RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m q) ∨ (¬ In j m ∧ Ro j m q)
  let Rl : Nat → Nat → DataMem → DataMem → Prop := fun i m d d' ↦
    Lift.Keeps (KC r i (n i) (X i) job R W (cell i) S (wk i) m) d d' ∧ NoRd r i (n i) (X i) W S (wk i) m
  -- a thread's footprint at `m`, and in `drain` its `lock xadd`s up to `m` (`XOn`)
  let Ft : Nat → Nat → Prop := fun j m ↦ FootAt r j m (Wr j m) (Rd j m) ∧ (In j m → XOn r j (X j) job (n j) (m + 1))
  -- the counter is written only at a `lock xadd` of the mover in `drain`
  have hwc : ∀ j m q, InRange ctr 8 q → Wr j m q → ∃ v b, XaddAt r j m ctr v b := by
    rintro j m q hq (⟨-, hb | hwa | ⟨-, -, -, -, hnc⟩⟩ | ⟨hj, hw⟩)
    · exact absurd hq (hBc j q hb)
    · rw [← hl.ctrX j] at hq ⊢
      exact wrAt_ctr hl hwa hq
    · exact absurd hq (hl.ctrX j ▸ hnc)
    · exact absurd hw (hCc j m hj q hq)
  -- a `lock xadd` of the counter is a step of a thread in `drain` (out of it the thread keeps the counter)
  have hxin : ∀ j m v b', Ft j m → XaddAt r j m ctr v b' → In j m := fun j m v b' hF hx ↦
    Classical.byContradiction fun hj ↦ hx.not_quiet (hF.1.wr hx.is) fun q hq hw ↦
      hw.elim (fun h ↦ hj h.1) fun h ↦ hCc j m hj q hq h.2
  have hG : ∀ M, (∀ j m, m < M → Ft j m) → M ≤ b → CtrUp r ctr a M := fun M hF _ ↦
    ctrUp_of (T := T) hc0 hroom
      (fun m _ h2 ↦ ctr_move (hF (r.who m) m h2).1 (hwc (r.who m) m) (hlc m))
      fun j m v b' _ h2 hx ↦ by
        have hin := hxin j m v b' (hF j m h2) hx
        refine ⟨hInT j m hin, fun m' v' b'' _ h2' hx' ↦ ?_⟩
        have hin' := hxin j m' v' b'' (hF j m' (by omega)) hx'
        rw [← hl.ctrX j] at hx hx'
        exact (hF j m h2).2 hin m' m v' b'' v b' (hKp j m' (hInKp j m' hin')).2.1 h2' (Nat.lt_succ_self m) hx' hx
  have hA' : ∀ j M, (∀ m, m < M → In j m → ¬ IS r j m →
      Rl j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → In j m → Ft j m := fun j M hk m hm hj ↦
    ⟨(hA j M hk m hm hj).1.mono (fun _ h ↦ .inl ⟨hj, h⟩) fun _ h ↦ .inl ⟨hj, h⟩, fun _ ↦ (hA j M hk m hm hj).2⟩
  have hC' : ∀ j m, ¬ In j m → Ft j m := fun j m hj ↦
    ⟨(hC j m hj).mono (fun _ h ↦ .inr ⟨hj, h⟩) fun _ h ↦ .inr ⟨hj, h⟩, fun h ↦ absurd h hj⟩
  have hB' : ∀ i m, (m ≤ b → CtrUp r ctr a m) → Kp i m → ¬ IS r i m →
      (r.who m ≠ i → Ft (r.who m) m) →
      Rl i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
    intro i m hcm hi hn hf
    obtain ⟨t, ht, htr⟩ := hrun i m hi
    obtain ⟨hai, -, hmb⟩ := hKp i m hi
    have hc := hcm hmb.le
    refine ⟨keep_feet ht htr hn (fun hw ↦ (hf hw).1) (fun hw' q hK hw ↦ ?_) (hlib i m hi) h0,
      fun hw' t' ht' hst q hq hR ↦ ?_⟩
    · rcases hw with ⟨hj, hb | hwa | ⟨m', h1, h2, hwa, -⟩⟩ | ⟨hj, hw⟩
      · exact hB0 i _ m hi hj hw' q hK hb
      · exact wrAt_apart hl hc (Ne.symm hw') hai (hKp _ m (hInKp _ m hj)).1 (Nat.le_refl m) (Nat.le_refl m) hwa hK
      · exact wrAt_apart hl hc (Ne.symm hw') hai (hKp _ m (hInKp _ m hj)).1 (Nat.le_refl m) h2.le hwa hK
      · exact hCo i _ m hi hj hw' q hK hw
    · rcases (hf hw').1.rd ⟨rfl, hst⟩ t' ht' q hR with ⟨hj, hrd⟩ | ⟨hj, hro⟩
      · obtain ⟨m₀, v, b₀, w, h1, h2, hx, hwb, hs⟩ := hq
        rw [hl.ctrX i] at hx
        exact rdAt_apart hl hc (Ne.symm hw') (hKp _ m (hInKp _ m hj)).1 (Nat.le_refl m) (by omega) h2 hx hwb hrd hs
      · exact hCr i _ m hi hj hw' q hq hro
  have hF : ∀ j m, Ft j m := fun j m ↦
    feet_upto (Rl := Rl) (Gm := fun m ↦ m ≤ b → CtrUp r ctr a m) hG hA' hC'
      (fun i m hc hi ↦ hB' i m hc (hInKp i m hi)) (m + 1) j m (Nat.lt_succ_self m)
  exact ⟨hG b (fun j m _ ↦ hF j m) (Nat.le_refl b),
    fun i m hi hn ↦ hB' i m (hG m fun j m' _ ↦ hF j m') hi hn fun _ ↦ hF _ m, fun j m ↦ (hF j m).1⟩

/-- The rest of `relyR`, past its agreement on `KR`: the counter data and not falling, `J` and the stack staying
mapped. -/
def RelyRest (x : MachineData) (J : BitVec 64 → Prop) (S : Nat)
    (d₁ d₂ : DataMem) : Prop :=
  Mapped d₂ (ctrAt x) 8 ∧ wordOf d₁ (ctrAt x) 8 ≤ wordOf d₂ (ctrAt x) 8 ∧
    (∀ q, J q ∨ Own x S q → (d₁.get? q).isSome → (d₂.get? q).isSome)

/-- **`relyR` from `KC` kept** and the rest. -/
theorem relyR_of_keeps {i n m wk' : Nat} {x : MachineData} {cell' : BitVec 64}
    {d₁ d₂ : DataMem} (hk : Lift.Keeps (KC r i n x job R W cell' S wk' m) d₁ d₂) (hrest : RelyRest x J S d₁ d₂) :
    relyR x job J R cell' S d₁ d₂ :=
  ⟨fun q hq ↦ (hk q (.inl (hq.elim id id))).symm, hrest⟩

/-- **`relyC v w` from `KC` kept** after the `lock xadd` that claimed the tasks from `v` to `v + b`, and the rest:
the `hkeepC` of `drain_safe`. -/
theorem relyC_of_keeps {i n m wk' m₀ v b₀ w : Nat} {x : MachineData}
    {cell' : BitVec 64} {d₁ d₂ : DataMem} (hk : Lift.Keeps (KC r i n x job R W cell' S wk' m) d₁ d₂)
    (hrest : RelyRest x J S d₁ d₂) (hn : n ≤ m₀) (hm : m₀ < m) (hx : XaddAt r i m₀ (ctrAt x) v b₀)
    (hwb : w ≤ v + b₀) : relyC x job J R W cell' S wk' v w d₁ d₂ :=
  ⟨relyR_of_keeps hk hrest, fun q hq ↦
    (hk q (.inr ⟨m₀, v, b₀, w, hn, hm, hx, hwb, hq.elim id id⟩)).symm⟩

/-- **No other thread reads what thread `i`'s claim's library calls write** (`hnr`): from the footprints at every
move (`site_keeps`), those in `drain` apart by `rdAt_apart`, those out of it by `hCr`. -/
theorem site_noRead (hl : DispLay X job J R W cell S ctr) {a b : Nat} (hc : CtrUp r ctr a b)
    {In : Nat → Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (hIn : ∀ j m, In j m → a ≤ n j ∧ n j ≤ m ∧ m < b)
    (hfeet : ∀ j m, FootAt r j m (fun q ↦ (In j m ∧ WrD r j (n j) (X j) W S (wk j) (B j) m q) ∨ (¬ In j m ∧ Wo j m q))
      (fun q ↦ (In j m ∧ RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m q) ∨ (¬ In j m ∧ Ro j m q)))
    {i m₀ v b₀ w M n₀ : Nat} {F : BitVec 64 → Prop}
    (hCr : ∀ j k, m₀ < k → k < M → ¬ In j k → j ≠ i → ∀ q, siteW (X i) W S (wk i) v w q → ¬ Ro j k q)
    (ha₀ : a ≤ m₀) (hM : M ≤ b) (hx : XaddAt r i m₀ ctr v b₀) (hwb : w ≤ v + b₀) :
    Lift.NoReadOn r i F (siteW (X i) W S (wk i) v w) n₀ (m₀ + 1) M :=
  noRead_feet fun k h1 h2 hw ↦ ⟨_, _, hfeet (r.who k) k, fun q hq hR ↦ by
    rcases hR with ⟨hj, hrd⟩ | ⟨hj, hro⟩
    · exact rdAt_apart hl hc (Ne.symm hw) (hIn _ k hj).1 (by omega) ha₀ (by omega) hx hwb hrd hq
    · exact hCr _ k (by omega) h2 hj hw q hq hro⟩

end

end ProverAsm.Threads.Pool
