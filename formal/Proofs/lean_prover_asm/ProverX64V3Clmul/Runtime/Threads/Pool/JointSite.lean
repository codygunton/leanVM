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
- `ctrUp_feet`: the counter not falling and not wrapping (`CtrUp`, from `ctrUp_of`), and mapped, from the movers'
  footprints and their `lock xadd`s (`XOn`);
- `site_keep_step`: one thread's rely at one move from the mover's footprint and `CtrUp` up to the move after;
- `site_keeps`: the joint induction at the site, with `CtrUp` as a fact of the moves before each moment.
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

/-- **Bytes apart from a thread's `KR` and from every claim's are apart from its `KC`**: the premise `hB0` for a
buffer at `drain`'s entry that names only such bytes (a worker's loop frame). -/
theorem kc_apart {i n m wk' : Nat} {x : MachineData} {job : Job} {R : BitVec 64 → Prop}
    {W : Claim → BitVec 64 → Prop} {cell : BitVec 64} {S : Nat} {P : BitVec 64 → Prop}
    (hK : ∀ q, P q → ¬ KR x job R cell S q) (hW : ∀ c q, P q → ¬ W c q) :
    ∀ q, KC r i n x job R W cell S wk' m q → ¬ P q := by
  rintro q (h | ⟨_, _, _, _, _, _, _, _, h⟩) hp
  · exact hK q hp h
  · exact hW _ q hp h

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

/-- **What thread `j`'s buffer may still hold of `drain`, entered at `n`, at the move `m`**: what it held at the
entry (`B`), or what `drain` may have written at a step of it before `m`, apart from the counter. A thread back from
`drain` holds that until a locked instruction drains its buffer. -/
def WrE (r : Run (arch lib Call Spawn)) (j n : Nat) (x : MachineData) (W : Claim → BitVec 64 → Prop) (S wk : Nat)
    (B : BitVec 64 → Prop) (m : Nat) (q : BitVec 64) : Prop :=
  B q ∨ ∃ m', n ≤ m' ∧ m' < m ∧ WrAt r j n x (siteW x W S wk) m' q ∧ ¬ InRange (ctrAt x) 8 q

/-- **What thread `j` of a dispatch may write, or name in its buffer, at the move `m`**: in `drain` (`In`) `WrD`;
out of it `Wo`, or, once it has entered `drain` in the window (`Kp`), what its buffer may still hold of `drain`
(`WrE`). -/
def WrS (r : Run (arch lib Call Spawn)) (In Kp : Nat → Nat → Prop) (n : Nat → Nat) (X : Nat → MachineData)
    (W : Claim → BitVec 64 → Prop) (S : Nat) (wk : Nat → Nat) (B : Nat → BitVec 64 → Prop)
    (Wo : Nat → Nat → BitVec 64 → Prop) (j m : Nat) (q : BitVec 64) : Prop :=
  (In j m ∧ WrD r j (n j) (X j) W S (wk j) (B j) m q) ∨
    (¬ In j m ∧ (Wo j m q ∨ (Kp j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q)))

/-- **What thread `j` of a dispatch may read at the move `m`**: in `drain` (`In`) `RdAt`, out of it `Ro`. -/
def RdS (r : Run (arch lib Call Spawn)) (In : Nat → Nat → Prop) (n : Nat → Nat) (X : Nat → MachineData) (job : Job)
    (R : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) (S : Nat) (wk : Nat → Nat)
    (Ro : Nat → Nat → BitVec 64 → Prop) (j m : Nat) (q : BitVec 64) : Prop :=
  (In j m ∧ RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m q) ∨ (¬ In j m ∧ Ro j m q)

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

/-- The rest of `relyR`, past its agreement on `KR`: the counter data and not falling, `J` and the stack staying
mapped. -/
def RelyRest (x : MachineData) (J : BitVec 64 → Prop) (S : Nat)
    (d₁ d₂ : DataMem) : Prop :=
  Mapped d₂ (ctrAt x) 8 ∧ wordOf d₁ (ctrAt x) 8 ≤ wordOf d₂ (ctrAt x) 8 ∧
    (∀ q, J q ∨ Own x S q → (d₁.get? q).isSome → (d₂.get? q).isSome)

omit [Host] in
theorem foldl_put_some {K : BitVec 64 → Prop} {q : BitVec 64} (hq : K q) :
    ∀ (bs : List (BitVec 64 × Option UInt8)) {m : DataMem}, (∀ x ∈ bs, K x.1 → x.2.isSome) →
      (m.get? q).isSome → ((bs.foldl put m).get? q).isSome
  | [], _, _, h => h
  | x :: bs, m, hb, h => by
    rw [List.foldl_cons]
    refine foldl_put_some hq bs (fun y hy ↦ hb y (List.mem_cons_of_mem _ hy)) ?_
    rw [get_put]
    split
    · next he => exact hb x List.mem_cons_self (he ▸ hq)
    · exact h

/-- **No entry writes `none` to a byte of `K`, and memory holds each byte of `K`**, at the moment `m`: no store of
the run unmaps one. -/
def SomeOn (r : Run (arch lib Call Spawn)) (K : BitVec 64 → Prop) (m : Nat) : Prop :=
  (∀ q, K q → ((r.s m).mem.get? q).isSome) ∧
    ∀ j, ∀ e ∈ ((r.s m).buf j).flatten, ∀ y ∈ e.bytes, K y.1 → y.2.isSome

/-- Under `SomeOn`, every thread's view holds each byte of `K`. -/
theorem SomeOn.view {K : BitVec 64 → Prop} {m : Nat} (h : SomeOn r K m) (i : Nat) {q : BitVec 64} (hq : K q) :
    (((r.s m).view (arch lib Call Spawn) i).get? q).isSome := by
  rw [view_eq, foldl_apply]
  refine foldl_put_some hq _ (fun x hx hK ↦ ?_) (h.1 q hq)
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
  exact h.2 i e he x hx hK

/-- A thread's view agrees with memory at a byte its buffer does not name. -/
theorem view_off {i m : Nat} {K : BitVec 64 → Prop} (h : BufIn r i m fun q ↦ ¬ K q) {q : BitVec 64} (hq : K q) :
    ((r.s m).view (arch lib Call Spawn) i).get? q = (r.s m).mem.get? q := by
  rw [view_eq]
  refine Lift.get_apply_nmem q _ _ fun hm ↦ ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  obtain ⟨e, he, hy⟩ := List.mem_flatMap.mp hy
  exact h e he y hy hq

omit [Host] in
theorem ctr_byte {c : BitVec 64} {k : Nat} (hk : k < 8) : InRange c 8 (c + BitVec.ofNat 64 k) := by
  unfold InRange
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := c.isLt
  omega

/-- **A thread within its footprint buffers no byte of the counter**, at the move and after it, when its footprint
names the counter only at its `lock xadd`, which drains the buffer. -/
theorem ctr_off {ctr : BitVec 64} {j m : Nat} {Wr Rd : BitVec 64 → Prop} (hf : FootAt r j m Wr Rd)
    (hw : ∀ q, InRange ctr 8 q → Wr q → ∃ v b, XaddAt r j m ctr v b) :
    BufIn r j m (fun q ↦ ¬ InRange ctr 8 q) ∧ BufIn r j (m + 1) (fun q ↦ ¬ InRange ctr 8 q) := by
  by_cases hx : ∃ v b, XaddAt r j m ctr v b
  · obtain ⟨v, b, hx⟩ := hx
    exact ⟨fun e he ↦ by simp [hx.pre] at he, fun e he ↦ by simp [hx.post] at he⟩
  have h0 : BufIn r j m (fun q ↦ ¬ InRange ctr 8 q) := fun e he y hy hc ↦ hx (hw _ hc (hf.buf e he y hy))
  exact ⟨h0, bufIn_next h0 fun hIS e he ↦ ((hf.wr hIS).2 e he).imp id fun h y hy hc ↦
    hx (hw _ hc (Classical.byContradiction (h y hy)))⟩

/-- **The counter stays mapped** from `a` up to `M` when each move leaves its bytes or is a `lock xadd`. -/
theorem ctr_mapped {ctr : BitVec 64} {a M : Nat} (h0 : Mapped (r.s a).mem ctr 8)
    (hmv : ∀ m, a ≤ m → m < M →
      (∀ k < 8, (r.s (m + 1)).mem.get? (ctr + BitVec.ofNat 64 k) = (r.s m).mem.get? (ctr + BitVec.ofNat 64 k)) ∨
        ∃ v b, XaddAt r (r.who m) m ctr v b) :
    ∀ e, a + e ≤ M → Mapped (r.s (a + e)).mem ctr 8
  | 0, _ => h0
  | e + 1, he => by
    rw [show a + (e + 1) = a + e + 1 by omega]
    rcases hmv (a + e) (by omega) (by omega) with hs | ⟨v, b, hx⟩
    · exact fun k hk ↦ by rw [hs k hk]; exact ctr_mapped h0 hmv e (by omega) k hk
    · exact hx.after.1

/-- **The counter does not fall or wrap from `a` up to `M`, and stays mapped there**, when each mover in `[a, M)` is
within a footprint `Wr` naming the counter only at a `lock xadd` of a thread in `drain` (`In`, `hwc`), and of the
`lock xadd`s of a thread in `drain` only the last starts past the tasks (`hxo`, `XOn`). -/
theorem ctrUp_feet (hl : DispLay X job J R W cell S ctr) {a M T : Nat}
    (hc0 : wordOf (r.s a).mem ctr 8 ≤ job.tasks) (hm0 : Mapped (r.s a).mem ctr 8)
    (hroom : job.tasks + 4096 * (T + 2) ≤ 2 ^ 64) {In : Nat → Nat → Prop} {n : Nat → Nat}
    {Wr Rd : Nat → Nat → BitVec 64 → Prop} (hIn : ∀ j m, In j m → j < T ∧ n j ≤ m)
    (hF : ∀ m, a ≤ m → m < M → FootAt r (r.who m) m (Wr (r.who m) m) (Rd (r.who m) m))
    (hwc : ∀ m q, a ≤ m → m < M → InRange ctr 8 q → Wr (r.who m) m q →
      In (r.who m) m ∧ ∃ v b, XaddAt r (r.who m) m ctr v b)
    (hxo : ∀ m, a ≤ m → m < M → In (r.who m) m → XOn r (r.who m) (X (r.who m)) job (n (r.who m)) (m + 1))
    (hlc : ∀ m q, InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q) :
    CtrUp r ctr a M ∧ ∀ m, a ≤ m → m ≤ M → Mapped (r.s m).mem ctr 8 := by
  have hmv : ∀ m, a ≤ m → m < M →
      (∀ k < 8, (r.s (m + 1)).mem.get? (ctr + BitVec.ofNat 64 k) = (r.s m).mem.get? (ctr + BitVec.ofNat 64 k)) ∨
        ∃ v b, XaddAt r (r.who m) m ctr v b := fun m h1 h2 ↦
    ctr_move (hF m h1 h2) (fun q hq hw ↦ (hwc m q h1 h2 hq hw).2) (hlc m)
  -- a `lock xadd` of the counter is a step of a thread in `drain`
  have hxin : ∀ j m v b', a ≤ m → m < M → XaddAt r j m ctr v b' → r.who m = j ∧ In j m := by
    intro j m v b' h1 h2 hx
    obtain rfl : r.who m = j := hx.is.1
    exact ⟨rfl, Classical.byContradiction fun hn ↦
      hx.not_quiet ((hF m h1 h2).wr hx.is) (fun q hq hw ↦ hn (hwc m q h1 h2 hq hw).1) (hlc m)⟩
  refine ⟨ctrUp_of (T := T) hc0 hroom hmv fun j m v b' h1 h2 hx ↦ ?_, fun m h1 h2 ↦ ?_⟩
  · obtain ⟨hj, hin⟩ := hxin j m v b' h1 h2 hx
    refine ⟨(hIn j m hin).1, fun m' v' b'' h1' h2' hx' ↦ ?_⟩
    have hin' := (hxin j m' v' b'' h1' (by omega) hx').2
    have hxo' := hxo m h1 h2 (by rw [hj]; exact hin)
    rw [hj] at hxo'
    rw [← hl.ctrX j] at hx hx'
    exact hxo' m' m v' b'' v b' (hIn j m' hin').2 h2' (Nat.lt_succ_self m) hx' hx
  · have := ctr_mapped (r := r) hm0 (M := M) hmv (m - a) (by omega)
    rwa [show a + (m - a) = m by omega] at this

/-- **The joint rely of thread `i` at one move** (`site_keeps`' step): needing its rely at the move `m` (in `drain`
since `n i`, in the window from `a`), not its step, thread `i` keeps `KC i m` on its view, no other thread reads
`SW i m` (`NoRd`), and the rest of `relyR` holds (`RelyRest`), given the counter not falling or wrapping up to
`m + 1` when another thread moves (`hc`), mapped at `m` (`hm`), `i`'s buffer naming no byte of it at `m` (`hb`), and
the mover, if another thread, within a footprint `Wr`/`Rd` at `m` apart from `KC i m` and `SW i m` (`hKo`, `hRo`)
naming the counter only at its `lock xadd` (`hwc`). -/
theorem site_keep_step (hl : DispLay X job J R W cell S ctr) {a i m : Nat} {n : Nat → Nat}
    {t : Thr MachineState} (ht : (r.s m).thr i = some t) (htr : t.mode = .run) (hn : ¬ IS r i m) (ham : a ≤ m)
    (hc : r.who m ≠ i → CtrUp r ctr a (m + 1)) (hm : Mapped (r.s m).mem ctr 8)
    (hb : BufIn r i m (fun q ↦ ¬ InRange ctr 8 q))
    {Wr Rd : BitVec 64 → Prop} (hf : r.who m ≠ i → FootAt r (r.who m) m Wr Rd)
    (hwc : r.who m ≠ i → ∀ q, InRange ctr 8 q → Wr q → ∃ v b, XaddAt r (r.who m) m ctr v b)
    (hKo : r.who m ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wr q)
    (hRo : r.who m ≠ i → ∀ q, SW r i (n i) (X i) W S (wk i) m q → ¬ Rd q)
    (hlib : r.who m ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hlc : ∀ q, InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q) (hJ : SomeOn r J (m + 1))
    (h0 : BufsOk (r.s 0)) :
    Lift.Keeps (KC r i (n i) (X i) job R W (cell i) S (wk i) m)
      ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
    NoRd r i (n i) (X i) W S (wk i) m ∧
    RelyRest (X i) J S ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
  have hKC := keep_feet ht htr hn hf hKo hlib h0
  refine ⟨hKC, fun hw t' ht' hst q hq hR ↦ hRo hw q hq ((hf hw).rd ⟨rfl, hst⟩ t' ht' q hR), ?_⟩
  have hb1 : BufIn r i (m + 1) (fun q ↦ ¬ InRange ctr 8 q) := bufIn_next hb fun h ↦ absurd h hn
  -- a flush of `i`'s own leaves its view
  have hall : r.who m = i → Lift.Keeps (fun _ ↦ True)
      ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := fun hw ↦
    keep_feet (Wr := fun _ ↦ False) (Rd := fun _ ↦ False) ht htr hn (fun h ↦ absurd hw h)
      (fun h ↦ absurd hw h) (fun h ↦ absurd hw h) h0
  -- the counter on thread `i`'s view is the counter in memory
  have hvw : ∀ k, BufIn r i k (fun q ↦ ¬ InRange ctr 8 q) →
      wordOf ((r.s k).view (arch lib Call Spawn) i) ctr 8 = wordOf (r.s k).mem ctr 8 := fun k hb ↦
    wordOf_tr fun k' hk' ↦ view_off hb (ctr_byte hk')
  refine ⟨?_, ?_, fun q hq h1 ↦ hq.elim (fun h ↦ hJ.view i h) fun h ↦ ?_⟩
  · by_cases hw : r.who m = i
    · intro k hk
      rw [hl.ctrX i, hall hw _ trivial, view_off hb (ctr_byte hk)]
      exact hm k hk
    · have hm1 : Mapped (r.s (m + 1)).mem ctr 8 := by
        rcases ctr_move (hf hw) (hwc hw) hlc with hs | ⟨v, b', hx⟩
        · exact fun k hk ↦ by rw [hs k hk]; exact hm k hk
        · exact hx.after.1
      intro k hk
      rw [hl.ctrX i, view_off hb1 (ctr_byte hk)]
      exact hm1 k hk
  · by_cases hw : r.who m = i
    · rw [hl.ctrX i]
      exact Nat.le_of_eq (wordOf_tr fun k' _ ↦ hall hw _ trivial).symm
    · rw [hl.ctrX i, hvw m hb, hvw (m + 1) hb1]
      exact (hc hw).mono m ham (Nat.lt_succ_self m)
  · rw [hKC q (.inl (.inr (.inr (.inl h))))]
    exact h1

/-- **In the window a thread's footprint names the counter only at its `lock xadd` in `drain`**: `drain`'s writes
name it only there (`wrAt_ctr`), what a buffer held at the entry never (`hBc`), nor what a thread out of `drain`
writes (`hCc`). -/
theorem wrS_ctr (hl : DispLay X job J R W cell S ctr) {In Kp : Nat → Nat → Prop} {n : Nat → Nat}
    {B : Nat → BitVec 64 → Prop} {Wo : Nat → Nat → BitVec 64 → Prop} {a b : Nat}
    (hBc : ∀ j q, B j q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → ¬ In j m → ∀ q, InRange ctr 8 q → ¬ Wo j m q) {j m : Nat} {q : BitVec 64}
    (h1 : a ≤ m) (h2 : m < b) (hq : InRange ctr 8 q) (hw : WrS r In Kp n X W S wk B Wo j m q) :
    In j m ∧ ∃ v b, XaddAt r j m ctr v b := by
  rcases hw with ⟨hj, hb | hwa | ⟨-, -, -, -, hnc⟩⟩ | ⟨hj, hw | ⟨-, hb | ⟨-, -, -, -, hnc⟩⟩⟩
  · exact absurd hq (hBc j q hb)
  · rw [← hl.ctrX j] at hq ⊢
    exact ⟨hj, wrAt_ctr hl hwa hq⟩
  · exact absurd hq (hl.ctrX j ▸ hnc)
  · exact absurd hw (hCc j m h1 h2 hj q hq)
  · exact absurd hq (hBc j q hb)
  · exact absurd hq (hl.ctrX j ▸ hnc)

/-- **Thread `i`'s rely at one move of the window** (`site_keeps`' step, `site_keep_step` at the site's footprints):
needing it at `m` (`Kp i m`), not its step, thread `i` keeps `KC i m`, no other thread reads `SW i m`, and the rest of
`relyR` holds, given every thread within its footprint (`WrS`, `RdS`) with its `lock xadd`s in `drain` (`XOn`) at
the window's moves before `m` (`hGm`) and the mover, if another thread, at `m` (`hf`); the rest is `site_keeps`'
premises. -/
theorem site_rely_at (hl : DispLay X job J R W cell S ctr) {a b T : Nat}
    (hc0 : wordOf (r.s a).mem ctr 8 ≤ job.tasks) (hm0 : Mapped (r.s a).mem ctr 8)
    (hroom : job.tasks + 4096 * (T + 2) ≤ 2 ^ 64)
    {In Kp : Nat → Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop}
    {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (hJs : ∀ m, a < m → m ≤ b → SomeOn r J m)
    (hbuf : ∀ j m, Kp j m → BufIn r j (n j) (B j))
    (hInKp : ∀ j m, In j m → Kp j m)
    (hKp : ∀ j m, Kp j m → a ≤ n j ∧ n j ≤ m ∧ m < b)
    (hInT : ∀ j m, In j m → j < T)
    (hrun : ∀ i m, Kp i m → ∃ t, (r.s m).thr i = some t ∧ t.mode = .run)
    (hCo : ∀ i j m, Kp i m → ¬ In j m → j ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, Kp i m → ¬ In j m → j ≠ i → ∀ q, SW r i (n i) (X i) W S (wk i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, Kp i m → Kp j m → j ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ B j q)
    (hBc : ∀ j q, B j q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → ¬ In j m → ∀ q, InRange ctr 8 q → ¬ Wo j m q)
    (hlib : ∀ i m, Kp i m → r.who m ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hlc : ∀ m q, InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q)
    (h0 : BufsOk (r.s 0)) {i m : Nat}
    (hGm : ∀ j m', a ≤ m' → m' < m →
      FootAt r j m' (WrS r In Kp n X W S wk B Wo j m') (RdS r In n X job R W S wk Ro j m') ∧
        (In j m' → XOn r j (X j) job (n j) (m' + 1)))
    (hi : Kp i m) (hn : ¬ IS r i m)
    (hf : r.who m ≠ i → FootAt r (r.who m) m (WrS r In Kp n X W S wk B Wo (r.who m) m)
      (RdS r In n X job R W S wk Ro (r.who m) m) ∧
        (In (r.who m) m → XOn r (r.who m) (X (r.who m)) job (n (r.who m)) (m + 1))) :
    Lift.Keeps (KC r i (n i) (X i) job R W (cell i) S (wk i) m)
      ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
    NoRd r i (n i) (X i) W S (wk i) m ∧
    RelyRest (X i) J S ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
  obtain ⟨t, ht, htr⟩ := hrun i m hi
  obtain ⟨hai, hnm, hmb⟩ := hKp i m hi
  have ham : a ≤ m := Nat.le_trans hai hnm
  -- the counter up to `M ≤ m + 1` from the movers' footprints below `M`
  have hG : ∀ M, M ≤ b → (∀ m', a ≤ m' → m' < M →
      FootAt r (r.who m') m' (WrS r In Kp n X W S wk B Wo (r.who m') m')
        (RdS r In n X job R W S wk Ro (r.who m') m') ∧
      (In (r.who m') m' → XOn r (r.who m') (X (r.who m')) job (n (r.who m')) (m' + 1))) →
      CtrUp r ctr a M ∧ ∀ m', a ≤ m' → m' ≤ M → Mapped (r.s m').mem ctr 8 := fun M hMb hF ↦
    ctrUp_feet hl hc0 hm0 hroom (In := In) (n := n) (fun j m h ↦ ⟨hInT j m h, (hKp j m (hInKp j m h)).2.1⟩)
      (fun m h1 h2 ↦ (hF m h1 h2).1) (fun m q h1 h2 hq hw ↦ wrS_ctr hl hBc hCc h1 (by omega) hq hw)
      (fun m h1 h2 hin ↦ (hF m h1 h2).2 hin) hlc
  have hc := hG m hmb.le fun m' h1 h2 ↦ hGm _ m' h1 h2
  have hc1 : r.who m ≠ i → CtrUp r ctr a (m + 1) := fun hw ↦ (hG (m + 1) (by omega) fun m' h1 h2 ↦ by
    rcases Nat.lt_or_ge m' m with h' | h'
    · exact hGm _ m' h1 h'
    · obtain rfl : m' = m := by omega
      exact hf hw).1
  have hKo : r.who m ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ WrS r In Kp n X W S wk B Wo (r.who m) m q := by
    intro hw' q hK hw
    rcases hw with ⟨hj, hb | hwa | ⟨m', h1, h2, hwa, -⟩⟩ | ⟨hj, hw | ⟨hkj, hb | ⟨m', h1, h2, hwa, -⟩⟩⟩
    · exact hB0 i _ m hi (hInKp _ m hj) hw' q hK hb
    · exact wrAt_apart hl hc.1 (Ne.symm hw') hai (hKp _ m (hInKp _ m hj)).1 (Nat.le_refl m) (Nat.le_refl m) hwa hK
    · exact wrAt_apart hl hc.1 (Ne.symm hw') hai (hKp _ m (hInKp _ m hj)).1 (Nat.le_refl m) h2.le hwa hK
    · exact hCo i _ m hi hj hw' q hK hw
    · exact hB0 i _ m hi hkj hw' q hK hb
    · exact wrAt_apart hl hc.1 (Ne.symm hw') hai (hKp _ m hkj).1 (Nat.le_refl m) h2.le hwa hK
  have hRo : r.who m ≠ i → ∀ q, SW r i (n i) (X i) W S (wk i) m q → ¬ RdS r In n X job R W S wk Ro (r.who m) m q := by
    intro hw' q hq hR
    rcases hR with ⟨hj, hrd⟩ | ⟨hj, hro⟩
    · obtain ⟨m₀, v, b₀, w, h1, h2, hx, hwb, hs⟩ := hq
      rw [hl.ctrX i] at hx
      exact rdAt_apart hl hc.1 (Ne.symm hw') (hKp _ m (hInKp _ m hj)).1 (Nat.le_refl m) (by omega) h2 hx hwb hrd hs
    · exact hCr i _ m hi hj hw' q hq hro
  -- thread `i`'s buffer names no byte of the counter: at its entry by `hBc`, after by its footprint
  have hb0 : BufIn r i m (fun q ↦ ¬ InRange ctr 8 q) := by
    rcases Nat.eq_or_lt_of_le hnm with h | h
    · rw [← h]; exact (hbuf i m hi).mono fun q hq ↦ hBc i q hq
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact (ctr_off (hGm i m' (by omega) (by omega)).1
        fun q hq hw ↦ (wrS_ctr hl hBc hCc (by omega) (by omega) hq hw).2).2
  exact site_keep_step hl ht htr hn ham hc1 (hc.2 m ham (Nat.le_refl m)) hb0 (fun hw ↦ (hf hw).1)
    (fun hw q hq hw' ↦ (wrS_ctr hl hBc hCc ham hmb hq hw').2) hKo hRo (hlib i m hi) (hlc m)
    (hJs (m + 1) (by omega) (by omega)) h0

/-- **The joint rely of a dispatch's threads at a site, in the window `[a, b)`.** `In j m`: thread `j` is in `drain`
at the move `m`; `Kp i m` (`In` and after): thread `i` needs `KC i m` (its `KR` and its claims' bytes) kept at `m`,
and `SW i m` not read (`NoRd`); `Q j m`: thread `j` is, out of `drain`, in a phase whose footprint holds given a rely
`Rq` of its own (the dispatcher at its site's code). Given

- `hA`: a thread in `drain` with that rely up to `M` writes within `WrD` and reads within `RdAt` up to `M` (from
  `drain_safe_rd` and `foot_in_drain`), and of its `lock xadd`s only the last starts past the tasks (`XOn`);
- `hAq`, `hBq`: a thread in `Q` with its rely `Rq` up to `M`, and every thread within its footprint before the move,
  is within its footprint up to `M`, and its rely at a move holds when the mover, if another thread, is within its
  footprint;
- `hC`, `hCo`, `hCr`: a thread out of `drain` writes within some `Wo` (beside what its buffer may still hold of
  `drain`, `WrE`) apart from every `KC` and reads within some `Ro` apart from every `SW`;
- `hB0`: what a thread's buffer held at its entry is apart from every other thread's `KC`;
- `hlib`: `KC` holds no byte the library keeps on a mover's view (a flush of `i`'s own keeps its view: `self_keeps`,
  from `h0`, one value per byte in each group of the start's buffers);
- the layout (`DispLay`);
- the counter: mapped and at most `job.tasks` at the window's start `a` (`hm0`, `hc0`), room for `T + 2` batches
  past the tasks (`hroom`), the threads in `drain` below `T` (`hInT`), named by no buffer at a thread's entry
  (`hbuf`, `hBc`) and by no write out of `drain` (`hCc`), and no byte the library keeps (`hlc`);
- the job's bytes `J` unmapped by no entry, and mapped in memory, in the window (`hJs`);

the counter does not fall or wrap in the window (`CtrUp`, by `ctrUp_of`), each thread `i` has that rely at each
move of `Kp i` not its step, with the rest of `relyR` (`RelyRest`: the counter stays mapped and does not fall on its
view, as no buffer names it; its stack stays mapped, being kept; `J` stays mapped by `hJs`), each thread in `Q` its
rely `Rq`, and every thread is within its footprint at every move of the window (`WrS`, `RdS`). -/
theorem site_keeps (hl : DispLay X job J R W cell S ctr) {a b T : Nat}
    (hc0 : wordOf (r.s a).mem ctr 8 ≤ job.tasks) (hm0 : Mapped (r.s a).mem ctr 8)
    (hroom : job.tasks + 4096 * (T + 2) ≤ 2 ^ 64)
    {In Kp Q : Nat → Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop}
    {Wo Ro : Nat → Nat → BitVec 64 → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop}
    (hJs : ∀ m, a < m → m ≤ b → SomeOn r J m)
    (hbuf : ∀ j m, Kp j m → BufIn r j (n j) (B j))
    (hInKp : ∀ j m, In j m → Kp j m)
    (hKp : ∀ j m, Kp j m → a ≤ n j ∧ n j ≤ m ∧ m < b)
    (hQ : ∀ j m, Q j m → ¬ In j m ∧ a ≤ m ∧ m < b)
    (hInT : ∀ j m, In j m → j < T)
    (hrun : ∀ i m, Kp i m → ∃ t, (r.s m).thr i = some t ∧ t.mode = .run)
    (hA : ∀ j M, (∀ m, m < M → In j m → ¬ IS r j m →
        Lift.Keeps (KC r j (n j) (X j) job R W (cell j) S (wk j) m)
          ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j) ∧
        NoRd r j (n j) (X j) W S (wk j) m ∧
        RelyRest (X j) J S ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → In j m →
        FootAt r j m (WrD r j (n j) (X j) W S (wk j) (B j) m) (RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m) ∧
        XOn r j (X j) job (n j) (m + 1))
    (hAq : ∀ j M, (∀ m, m < M → Q j m → ¬ IS r j m →
        Rq j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r In Kp n X W S wk B Wo j' m') (RdS r In n X job R W S wk Ro j' m')) → Q j m →
        FootAt r j m (fun q ↦ Wo j m q ∨ (Kp j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q)) (Ro j m))
    (hBq : ∀ i m, Q i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (WrS r In Kp n X W S wk B Wo (r.who m) m)
        (RdS r In n X job R W S wk Ro (r.who m) m)) →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hC : ∀ j m, a ≤ m → m < b → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r In Kp n X W S wk B Wo j' m') (RdS r In n X job R W S wk Ro j' m')) →
      ¬ In j m → ¬ Q j m →
      FootAt r j m (fun q ↦ Wo j m q ∨ (Kp j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q)) (Ro j m))
    (hCo : ∀ i j m, Kp i m → ¬ In j m → j ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, Kp i m → ¬ In j m → j ≠ i → ∀ q, SW r i (n i) (X i) W S (wk i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, Kp i m → Kp j m → j ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ B j q)
    (hBc : ∀ j q, B j q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → ¬ In j m → ∀ q, InRange ctr 8 q → ¬ Wo j m q)
    (hlib : ∀ i m, Kp i m → r.who m ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hlc : ∀ m q, InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q)
    (h0 : BufsOk (r.s 0)) :
    CtrUp r ctr a b ∧
    (∀ i m, Kp i m → ¬ IS r i m →
      Lift.Keeps (KC r i (n i) (X i) job R W (cell i) S (wk i) m)
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
      NoRd r i (n i) (X i) W S (wk i) m ∧
      RelyRest (X i) J S ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) ∧
    (∀ i m, Q i m → ¬ IS r i m →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) ∧
    ∀ j m, a ≤ m → m < b →
      FootAt r j m (WrS r In Kp n X W S wk B Wo j m) (RdS r In n X job R W S wk Ro j m) := by
  let Wr := WrS r In Kp n X W S wk B Wo
  let Rd := RdS r In n X job R W S wk Ro
  let Rl : Nat → Nat → DataMem → DataMem → Prop := fun i m d d' ↦
    Lift.Keeps (KC r i (n i) (X i) job R W (cell i) S (wk i) m) d d' ∧ NoRd r i (n i) (X i) W S (wk i) m ∧
      RelyRest (X i) J S d d'
  -- the rely of a thread in `drain` or in `Q`
  let Rl' : Nat → Nat → DataMem → DataMem → Prop := fun i m d d' ↦ (In i m → Rl i m d d') ∧ (Q i m → Rq i m d d')
  -- a thread's footprint at a move `m` of the window, and in `drain` its `lock xadd`s up to `m` (`XOn`)
  let Ft : Nat → Nat → Prop := fun j m ↦ a ≤ m → m < b →
    FootAt r j m (Wr j m) (Rd j m) ∧ (In j m → XOn r j (X j) job (n j) (m + 1))
  -- in the window, the counter is written only at a `lock xadd` of the mover in `drain`
  have hwc : ∀ j m q, a ≤ m → m < b → InRange ctr 8 q → Wr j m q → In j m ∧ ∃ v b, XaddAt r j m ctr v b :=
    fun _ _ _ h1 h2 hq hw ↦ wrS_ctr hl hBc hCc h1 h2 hq hw
  -- the counter's bound, and its bytes mapped, need only each mover's footprint
  have hG : ∀ M, (∀ m, a ≤ m → m < M → Ft (r.who m) m) → M ≤ b →
      CtrUp r ctr a M ∧ ∀ m, a ≤ m → m ≤ M → Mapped (r.s m).mem ctr 8 := fun M hF hMb ↦
    ctrUp_feet hl hc0 hm0 hroom (In := In) (n := n) (Wr := Wr) (Rd := Rd)
      (fun j m h ↦ ⟨hInT j m h, (hKp j m (hInKp j m h)).2.1⟩) (fun m h1 h2 ↦ (hF m h1 h2 h1 (by omega)).1)
      (fun m q h1 h2 hq hw ↦ hwc _ m q h1 (by omega) hq hw) (fun m h1 h2 hin ↦ (hF m h1 h2 h1 (by omega)).2 hin)
      hlc
  have hA' : ∀ j M, (∀ m, m < M → (In j m ∨ Q j m) → ¬ IS r j m →
      Rl' j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j m', m' < m → Ft j m') → (In j m ∨ Q j m) → Ft j m := by
    intro j M hk m hm hGm hj _ _
    rcases hj with hj | hq
    · have h := hA j M (fun m' h1 h2 h3 ↦ (hk m' h1 (.inl h2) h3).1 h2) m hm hj
      exact ⟨h.1.mono (fun _ h ↦ .inl ⟨hj, h⟩) fun _ h ↦ .inl ⟨hj, h⟩, fun _ ↦ h.2⟩
    · obtain ⟨hnq, -, hmb⟩ := hQ j m hq
      exact ⟨(hAq j M (fun m' h1 h2 h3 ↦ (hk m' h1 (.inr h2) h3).2 h2) m hm
        (fun j' m' h1 h2 ↦ (hGm j' m' h2 h1 (by omega)).1) hq).mono
        (fun _ h ↦ .inr ⟨hnq, h⟩) fun _ h ↦ .inr ⟨hnq, h⟩, fun h ↦ absurd h hnq⟩
  have hC' : ∀ j m, (∀ j m', m' < m → Ft j m') → ¬ (In j m ∨ Q j m) → Ft j m := fun j m hGm hj h1 h2 ↦
    ⟨(hC j m h1 h2 (fun j' m' g1 g2 ↦ (hGm j' m' g2 g1 (by omega)).1) (fun h ↦ hj (.inl h))
      fun h ↦ hj (.inr h)).mono (fun _ h ↦ .inr ⟨fun h' ↦ hj (.inl h'), h⟩)
      fun _ h ↦ .inr ⟨fun h' ↦ hj (.inl h'), h⟩, fun h ↦ absurd (.inl h) hj⟩
  have hB' : ∀ i m, (∀ j m', m' < m → Ft j m') → Kp i m → ¬ IS r i m →
      (r.who m ≠ i → Ft (r.who m) m) →
      Rl i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
    fun i m hGm hi hn hf ↦
    have hm := hKp i m hi
    site_rely_at hl hc0 hm0 hroom hJs hbuf hInKp hKp hInT hrun hCo hCr hB0 hBc hCc hlib hlc h0
      (fun j m' h1 h2 ↦ hGm j m' h2 h1 (by omega)) hi hn fun hw ↦ hf hw (by omega) hm.2.2
  have hB'' : ∀ i m, (∀ j m', m' < m → Ft j m') → (In i m ∨ Q i m) → ¬ IS r i m →
      (r.who m ≠ i → Ft (r.who m) m) →
      Rl' i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
    fun i m hGm _ hn hf ↦ ⟨fun hIn ↦ hB' i m hGm (hInKp i m hIn) hn hf, fun hq ↦
      hBq i m hq hn fun hw ↦ (hf hw (hQ i m hq).2.1 (hQ i m hq).2.2).1⟩
  have hF : ∀ j m, Ft j m := fun j m ↦
    feet_upto (In := fun j m ↦ In j m ∨ Q j m) (Rl := Rl') (Gm := fun M ↦ ∀ j m, m < M → Ft j m) (fun _ h ↦ h)
      hA' hC' hB'' (m + 1) j m (Nat.lt_succ_self m)
  exact ⟨(hG b (fun m _ _ ↦ hF _ m) (Nat.le_refl b)).1,
    fun i m hi hn ↦ hB' i m (fun j m' _ ↦ hF j m') hi hn fun _ ↦ hF _ m,
    fun i m hq hn ↦ (hB'' i m (fun j m' _ ↦ hF j m') (.inr hq) hn fun _ ↦ hF _ m).2 hq,
    fun j m h1 h2 ↦ (hF j m h1 h2).1⟩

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
    {In Kp : Nat → Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (hIn : ∀ j m, In j m → a ≤ n j ∧ n j ≤ m ∧ m < b)
    (hfeet : ∀ j m, a ≤ m → m < b →
      FootAt r j m (WrS r In Kp n X W S wk B Wo j m) (RdS r In n X job R W S wk Ro j m))
    {i m₀ v b₀ w M n₀ : Nat} {F : BitVec 64 → Prop}
    (hCr : ∀ j k, m₀ < k → k < M → ¬ In j k → j ≠ i → ∀ q, siteW (X i) W S (wk i) v w q → ¬ Ro j k q)
    (ha₀ : a ≤ m₀) (hM : M ≤ b) (hx : XaddAt r i m₀ ctr v b₀) (hwb : w ≤ v + b₀) :
    Lift.NoReadOn r i F (siteW (X i) W S (wk i) v w) n₀ (m₀ + 1) M :=
  noRead_feet fun k h1 h2 hw ↦ ⟨_, _, hfeet (r.who k) k (by omega) (by omega), fun q hq hR ↦ by
    rcases hR with ⟨hj, hrd⟩ | ⟨hj, hro⟩
    · exact rdAt_apart hl hc (Ne.symm hw) (hIn _ k hj).1 (by omega) ha₀ (by omega) hx hwb hrd hq
    · exact hCr _ k (by omega) h2 hj hw q hq hro⟩

end

end ProverAsm.Threads.Pool
