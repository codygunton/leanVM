import ProverX64V3Clmul.Runtime.Threads.Pool.Counter
import ProverX64V3Clmul.Runtime.Threads.Site.Generic

/-!
# A dispatch's threads at a site: their footprints apart (threads, step 2)

The drains `u` of one dispatch run on one job (`Site/Generic.lean`'s names), drain `u` by thread `th u`, each with its
own `drain` frame data `X u`, worker number `wk u`, `WORKER_ID` cell `cell u`, and the stack budget `S`, all on one
counter `ctr`. One thread may run several drains of one dispatch, one after the other (a worker that joins again,
`Pool/SiteFeet.lean`). `DispLay` is their layout: each drain's stack apart from what the drains of every other thread
keep (`KR`), the counter apart from every drain's `KR` and from the job's claim bytes, claim bytes apart from what
every drain keeps and from every stack, and claims on disjoint task ranges apart.

- `KC i n m`: what thread `i`, in `drain` since `n`, needs kept at the move `m`: its `KR`, and the bytes of each claim
  it made before `m` (`relyC`'s agreement);
- `xadd_disjoint`: the `lock xadd`s of two threads take disjoint task ranges, the counter not falling;
- `wrAt_apart`: what a drain of another thread may write (`WrAt`) is apart from drain `u`'s `KC`;
- `rdAt_apart`: what a drain of another thread may read (`RdAt`) is apart from what drain `u`'s claim's library
  calls write (`siteW`), `Atomic`'s premise `NoReadOn`;
- `ctrUp_feet`: the counter not falling and not wrapping (`CtrUp`, from `ctrUp_of`), and mapped, from the movers'
  footprints and their `lock xadd`s (`XOn`);
- `site_keep_step`: one thread's rely at one move from the mover's footprint and `CtrUp` up to the move after;
- `site_rely_at`: that step at the site's footprints, for the joint induction (`Pool/SiteFeet.lean`'s `site_feet`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk
open ProverAsm.Threads.Lift (IS)

/-- **The layout of a dispatch's threads at a site.** -/
structure DispLay [Kraken.Labels] (th : Nat → Nat) (X : Nat → MachineData) (job : Job) (J R : BitVec 64 → Prop)
    (W : Claim → BitVec 64 → Prop) (cell : Nat → BitVec 64) (S : Nat) (ctr : BitVec 64) : Prop where
  ctrX : ∀ j, ctrAt (X j) = ctr
  geo : ∀ j, ProverAsm.Runtime.DrainWalk.Geo (X j)
  ownKR : ∀ i j, th i ≠ th j → ∀ q, Own (X j) S q → ¬ KR (X i) job R (cell i) S q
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

variable {th : Nat → Nat} {X : Nat → MachineData} {job : Job} {J R : BitVec 64 → Prop}
  {W : Claim → BitVec 64 → Prop} {cell : Nat → BitVec 64} {S : Nat} {ctr : BitVec 64} {wk : Nat → Nat}

/-- Claims of two threads, made in a window where the counter does not fall, write apart. -/
theorem claims_disjoint (hl : DispLay th X job J R W cell S ctr) {a b : Nat} (hc : CtrUp r ctr a b)
    {i j m₁ m₂ v₁ b₁ w₁ v₂ b₂ w₂ : Nat} (hij : i ≠ j) (h₁ : XaddAt r i m₁ ctr v₁ b₁)
    (h₂ : XaddAt r j m₂ ctr v₂ b₂) (ha₁ : a ≤ m₁) (hb₁ : m₁ < b) (ha₂ : a ≤ m₂) (hb₂ : m₂ < b)
    (hw₁ : w₁ ≤ v₁ + b₁) (hw₂ : w₂ ≤ v₂ + b₂) {k₁ k₂ : Nat} {q : BitVec 64} (hq₁ : W (clOf v₁ w₁ k₁) q) :
    ¬ W (clOf v₂ w₂ k₂) q := fun hq₂ ↦ by
  obtain ⟨t, t1, t2, t3, t4⟩ := hl.wTasks _ _ q hq₁ hq₂
  exact xadd_disjoint hc hij h₁ h₂ ha₁ hb₁ ha₂ hb₂ ⟨t1, by simp only [clOf] at t2; omega⟩
    ⟨t3, by simp only [clOf] at t4; omega⟩

/-- **What a drain `j` of another thread may write is apart from what drain `i` needs kept**: its frame (its own
stack), the counter, and its claims' bytes and stack (`siteW`), against `i`'s `KR` and `i`'s claims made in the
window. -/
theorem wrAt_apart (hl : DispLay th X job J R W cell S ctr) {a b : Nat} (hc : CtrUp r ctr a b) {i j n n' m m' : Nat}
    (hij : th i ≠ th j) (hn : a ≤ n) (hn' : a ≤ n') (hm : m ≤ b) (hm' : m' ≤ m) {q : BitVec 64}
    (hw : WrAt r (th j) n' (X j) (siteW (X j) W S (wk j)) m' q) :
    ¬ KC r (th i) n (X i) job R W (cell i) S (wk i) m q := by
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

/-- **What a drain `j` of another thread may read is apart from what drain `i`'s claim's library calls write**
(`siteW`, the claim's bytes and `i`'s stack), the claim made in the window. -/
theorem rdAt_apart (hl : DispLay th X job J R W cell S ctr) {a b : Nat}
    (hc : CtrUp r ctr a b) {i j n' m m₀ v b₀ w : Nat} (hij : th i ≠ th j) (hn' : a ≤ n') (hm : m ≤ b)
    (ha₀ : a ≤ m₀) (hb₀ : m₀ < b) (hx : XaddAt r (th i) m₀ ctr v b₀) (hwb : w ≤ v + b₀) {q : BitVec 64}
    (hrd : RdAt r (th j) n' (X j) job (siteRd (X j) R W S (wk j)) m q) :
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

/-- **What thread `j` of a dispatch may write, or name in its buffer, at the move `m`**: in a drain `u` of it (`In`)
`WrD`; in none, `Wo`, or what its buffer may still hold of a drain it entered in the window (`Kp`, `WrE`). -/
def WrS (r : Run (arch lib Call Spawn)) (In Kp : Nat → Nat → Prop) (th n : Nat → Nat) (X : Nat → MachineData)
    (W : Claim → BitVec 64 → Prop) (S : Nat) (wk : Nat → Nat) (B : Nat → BitVec 64 → Prop)
    (Wo : Nat → Nat → BitVec 64 → Prop) (j m : Nat) (q : BitVec 64) : Prop :=
  (∃ u, th u = j ∧ In u m ∧ WrD r j (n u) (X u) W S (wk u) (B u) m q) ∨
    ((∀ u, th u = j → ¬ In u m) ∧
      (Wo j m q ∨ ∃ u, th u = j ∧ Kp u m ∧ WrE r j (n u) (X u) W S (wk u) (B u) m q))

/-- **What thread `j` of a dispatch may read at the move `m`**: in a drain `u` of it (`In`) `RdAt`, in none `Ro`. -/
def RdS (r : Run (arch lib Call Spawn)) (In : Nat → Nat → Prop) (th n : Nat → Nat) (X : Nat → MachineData) (job : Job)
    (R : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) (S : Nat) (wk : Nat → Nat)
    (Ro : Nat → Nat → BitVec 64 → Prop) (j m : Nat) (q : BitVec 64) : Prop :=
  (∃ u, th u = j ∧ In u m ∧ RdAt r j (n u) (X u) job (siteRd (X u) R W S (wk u)) m q) ∨
    ((∀ u, th u = j → ¬ In u m) ∧ Ro j m q)

/-- **`drain` at the site writes the counter only by its `lock xadd`s**: its frame and its claims' bytes (`siteW`)
are apart from it. -/
theorem wrAt_ctr (hl : DispLay th X job J R W cell S ctr) {i j n m : Nat} {q : BitVec 64}
    (hw : WrAt r i n (X j) (siteW (X j) W S (wk j)) m q) (hq : InRange (ctrAt (X j)) 8 q) :
    ∃ v b, XaddAt r i m (ctrAt (X j)) v b := by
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
within a footprint `Wr` naming the counter only at a `lock xadd` in a drain of the mover (`In`, `hwc`), and of the
`lock xadd`s of a thread in a drain `u` only the last from `n u` on starts past the tasks (`hxo`, `XOn`); the drains
in `drain` at the moves before `M` lie in the finite set `U`, with room for `|U| + 2` batches past the tasks. -/
theorem ctrUp_feet (hl : DispLay th X job J R W cell S ctr) {a M : Nat} {U : Finset Nat}
    (hc0 : wordOf (r.s a).mem ctr 8 ≤ job.tasks) (hm0 : Mapped (r.s a).mem ctr 8)
    (hroom : job.tasks + 4096 * (U.card + 2) ≤ 2 ^ 64) {In : Nat → Nat → Prop} {n : Nat → Nat}
    {Wr Rd : Nat → Nat → BitVec 64 → Prop} (hIn : ∀ u m, m < M → In u m → u ∈ U ∧ n u ≤ m)
    (hF : ∀ m, a ≤ m → m < M → FootAt r (r.who m) m (Wr (r.who m) m) (Rd (r.who m) m))
    (hwc : ∀ m q, a ≤ m → m < M → InRange ctr 8 q → Wr (r.who m) m q →
      ∃ u, th u = r.who m ∧ In u m ∧ ∃ v b, XaddAt r (r.who m) m ctr v b)
    (hxo : ∀ m u, a ≤ m → m < M → th u = r.who m → In u m → XOn r (th u) (X u) job (n u) (m + 1))
    (hlc : ∀ m q, m < M → InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q) :
    CtrUp r ctr a M ∧ ∀ m, a ≤ m → m ≤ M → Mapped (r.s m).mem ctr 8 := by
  have hmv : ∀ m, a ≤ m → m < M →
      (∀ k < 8, (r.s (m + 1)).mem.get? (ctr + BitVec.ofNat 64 k) = (r.s m).mem.get? (ctr + BitVec.ofNat 64 k)) ∨
        ∃ v b, XaddAt r (r.who m) m ctr v b := fun m h1 h2 ↦
    ctr_move (hF m h1 h2) (fun q hq hw ↦ let ⟨_, _, _, h⟩ := hwc m q h1 h2 hq hw; h) (hlc m · h2)
  -- a `lock xadd` of the counter is a step of a thread in one of its drains
  have hxin : ∀ j m v b', a ≤ m → m < M → XaddAt r j m ctr v b' → r.who m = j ∧ ∃ u, th u = j ∧ In u m := by
    intro j m v b' h1 h2 hx
    obtain rfl : r.who m = j := hx.is.1
    refine ⟨rfl, Classical.byContradiction fun hn ↦ hx.not_quiet ((hF m h1 h2).wr hx.is) (fun q hq hw ↦ hn ?_)
      (hlc m · h2)⟩
    obtain ⟨u, hu, hin, -⟩ := hwc m q h1 h2 hq hw
    exact ⟨u, hu, hin⟩
  refine ⟨ctrUp_of (U := U) (th := th) (s := n) hc0 hroom hmv fun j m v b' h1 h2 hx ↦ ?_, fun m h1 h2 ↦ ?_⟩
  · obtain ⟨hj, u, hu, hin⟩ := hxin j m v b' h1 h2 hx
    refine ⟨u, (hIn u m h2 hin).1, hu, (hIn u m h2 hin).2, fun m' v' b'' h1' hs h2' hx' ↦ ?_⟩
    have hxo' := hxo m u h1 h2 (hu.trans hj.symm) hin
    rw [hu] at hxo'
    rw [← hl.ctrX u] at hx hx'
    exact hxo' m' m v' b'' v b' hs h2' (Nat.lt_succ_self m) hx' hx
  · have := ctr_mapped (r := r) hm0 (M := M) hmv (m - a) (by omega)
    rwa [show a + (m - a) = m by omega] at this

/-- **The joint rely of drain `u` of thread `i` at one move**: needing its rely at the move `m` (in `drain`
since `n u`, in the window from `a`), not its step, thread `i` keeps `KC i (n u) m` on its view, no other thread reads
`SW i (n u) m` (`NoRd`), and the rest of `relyR` holds (`RelyRest`), given the counter not falling or wrapping up to
`m + 1` when another thread moves (`hc`), mapped at `m` (`hm`), `i`'s buffer naming no byte of it at `m` (`hb`), and
the mover, if another thread, within a footprint `Wr`/`Rd` at `m` apart from `KC` and `SW` (`hKo`, `hRo`)
naming the counter only at its `lock xadd` (`hwc`). -/
theorem site_keep_step (hl : DispLay th X job J R W cell S ctr) {a i u m : Nat} {n : Nat → Nat}
    {t : Thr MachineState} (ht : (r.s m).thr i = some t) (htr : t.mode = .run) (hn : ¬ IS r i m) (ham : a ≤ m)
    (hc : r.who m ≠ i → CtrUp r ctr a (m + 1)) (hm : Mapped (r.s m).mem ctr 8)
    (hb : BufIn r i m (fun q ↦ ¬ InRange ctr 8 q))
    {Wr Rd : BitVec 64 → Prop} (hf : r.who m ≠ i → FootAt r (r.who m) m Wr Rd)
    (hwc : r.who m ≠ i → ∀ q, InRange ctr 8 q → Wr q → ∃ v b, XaddAt r (r.who m) m ctr v b)
    (hKo : r.who m ≠ i → ∀ q, KC r i (n u) (X u) job R W (cell u) S (wk u) m q → ¬ Wr q)
    (hRo : r.who m ≠ i → ∀ q, SW r i (n u) (X u) W S (wk u) m q → ¬ Rd q)
    (hlib : r.who m ≠ i → ∀ q, KC r i (n u) (X u) job R W (cell u) S (wk u) m q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hlc : ∀ q, InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q) (hJ : SomeOn r J (m + 1))
    (h0 : BufsOk (r.s 0)) :
    Lift.Keeps (KC r i (n u) (X u) job R W (cell u) S (wk u) m)
      ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
    NoRd r i (n u) (X u) W S (wk u) m ∧
    RelyRest (X u) J S ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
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
      rw [hl.ctrX u, hall hw _ trivial, view_off hb (ctr_byte hk)]
      exact hm k hk
    · have hm1 : Mapped (r.s (m + 1)).mem ctr 8 := by
        rcases ctr_move (hf hw) (hwc hw) hlc with hs | ⟨v, b', hx⟩
        · exact fun k hk ↦ by rw [hs k hk]; exact hm k hk
        · exact hx.after.1
      intro k hk
      rw [hl.ctrX u, view_off hb1 (ctr_byte hk)]
      exact hm1 k hk
  · by_cases hw : r.who m = i
    · rw [hl.ctrX u]
      exact Nat.le_of_eq (wordOf_tr fun k' _ ↦ hall hw _ trivial).symm
    · rw [hl.ctrX u, hvw m hb, hvw (m + 1) hb1]
      exact (hc hw).mono m ham (Nat.lt_succ_self m)
  · rw [hKC q (.inl (.inr (.inr (.inl h))))]
    exact h1

/-- **In the window a thread's footprint names the counter only at its `lock xadd` in a drain of it**: `drain`'s
writes name it only there (`wrAt_ctr`), what a buffer held at the entry never (`hBc`), nor what a thread in no drain
writes (`hCc`). -/
theorem wrS_ctr (hl : DispLay th X job J R W cell S ctr) {In Kp : Nat → Nat → Prop} {n : Nat → Nat}
    {B : Nat → BitVec 64 → Prop} {Wo : Nat → Nat → BitVec 64 → Prop} {a b : Nat}
    (hBc : ∀ u q, B u q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → (∀ u, th u = j → ¬ In u m) → ∀ q, InRange ctr 8 q → ¬ Wo j m q) {j m : Nat}
    {q : BitVec 64} (h1 : a ≤ m) (h2 : m < b) (hq : InRange ctr 8 q) (hw : WrS r In Kp th n X W S wk B Wo j m q) :
    ∃ u, th u = j ∧ In u m ∧ ∃ v b, XaddAt r j m ctr v b := by
  rcases hw with ⟨u, hu, hj, hb | hwa | ⟨-, -, -, -, hnc⟩⟩ | ⟨hj, hw | ⟨u, -, -, hb | ⟨-, -, -, -, hnc⟩⟩⟩
  · exact absurd hq (hBc u q hb)
  · rw [← hl.ctrX u] at hq ⊢
    exact ⟨u, hu, hj, wrAt_ctr hl hwa hq⟩
  · exact absurd hq (hl.ctrX u ▸ hnc)
  · exact absurd hw (hCc j m h1 h2 hj q hq)
  · exact absurd hq (hBc u q hb)
  · exact absurd hq (hl.ctrX u ▸ hnc)

/-- **Drain `u`'s rely at one move of the window** (`site_keep_step` at the site's footprints, `site_feet`'s step):
needing it at `m` (`Kp u m`), not a step of its thread `th u`, the thread keeps `KC`, no other thread reads `SW`, and
the rest of `relyR` holds, given every thread within its footprint (`WrS`, `RdS`) with its `lock xadd`s in a drain
(`XOn`) at the window's moves before `m` (`hGm`) and the mover, if another thread, at `m` (`hf`): the counter's bound
up to `m + 1` from them (`ctrUp_feet`); each drain's buffer at its entry (`hbuf`, apart from the other threads'
drains' `KC`: `hB0`, and the counter: `hBc`), a thread in no drain writing within `Wo` apart from every other
thread's `KC` and the counter (`hCo`, `hCc`) and reading within `Ro` apart from every other thread's `SW` (`hCr`), the
library keeping none of them (`hlib`, `hlc`). -/
theorem site_rely_at (hl : DispLay th X job J R W cell S ctr) {a b : Nat} {U : Finset Nat}
    (hc0 : wordOf (r.s a).mem ctr 8 ≤ job.tasks) (hm0 : Mapped (r.s a).mem ctr 8)
    (hroom : job.tasks + 4096 * (U.card + 2) ≤ 2 ^ 64)
    {In Kp : Nat → Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop}
    {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (hJs : ∀ m, a < m → m ≤ b → SomeOn r J m)
    (hbuf : ∀ u m, Kp u m → BufIn r (th u) (n u) (B u))
    (hInKp : ∀ u m, In u m → Kp u m)
    (hrun : ∀ u m, Kp u m → ∃ t, (r.s m).thr (th u) = some t ∧ t.mode = .run)
    (hCo : ∀ i j m, Kp i m → (∀ u, th u = j → ¬ In u m) → j ≠ th i →
      ∀ q, KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, Kp i m → (∀ u, th u = j → ¬ In u m) → j ≠ th i →
      ∀ q, SW r (th i) (n i) (X i) W S (wk i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, Kp i m → Kp j m → th j ≠ th i →
      ∀ q, KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m q → ¬ B j q)
    (hBc : ∀ u q, B u q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → (∀ u, th u = j → ¬ In u m) → ∀ q, InRange ctr 8 q → ¬ Wo j m q)
    (hlib : ∀ i m, Kp i m → r.who m ≠ th i → ∀ q, KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hlc : ∀ m q, m < b → InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q)
    (h0 : BufsOk (r.s 0)) {i m : Nat} (hKp : ∀ u m', m' ≤ m → Kp u m' → a ≤ n u ∧ n u ≤ m' ∧ m' < b)
    (hInU : ∀ u m', m' ≤ m → In u m' → u ∈ U)
    (hGm : ∀ j m', a ≤ m' → m' < m →
      FootAt r j m' (WrS r In Kp th n X W S wk B Wo j m') (RdS r In th n X job R W S wk Ro j m') ∧
        (∀ u, th u = j → In u m' → XOn r j (X u) job (n u) (m' + 1)))
    (hi : Kp i m) (hn : ¬ IS r (th i) m)
    (hf : r.who m ≠ th i → FootAt r (r.who m) m (WrS r In Kp th n X W S wk B Wo (r.who m) m)
      (RdS r In th n X job R W S wk Ro (r.who m) m) ∧
        (∀ u, th u = r.who m → In u m → XOn r (r.who m) (X u) job (n u) (m + 1))) :
    Lift.Keeps (KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m)
      ((r.s m).view (arch lib Call Spawn) (th i)) ((r.s (m + 1)).view (arch lib Call Spawn) (th i)) ∧
    NoRd r (th i) (n i) (X i) W S (wk i) m ∧
    RelyRest (X i) J S ((r.s m).view (arch lib Call Spawn) (th i))
      ((r.s (m + 1)).view (arch lib Call Spawn) (th i)) := by
  obtain ⟨t, ht, htr⟩ := hrun i m hi
  obtain ⟨hai, hnm, hmb⟩ := hKp i m le_rfl hi
  have ham : a ≤ m := Nat.le_trans hai hnm
  -- the counter up to `M ≤ m + 1` from the movers' footprints below `M`
  have hG : ∀ M, M ≤ b → M ≤ m + 1 → (∀ m', a ≤ m' → m' < M →
      FootAt r (r.who m') m' (WrS r In Kp th n X W S wk B Wo (r.who m') m')
        (RdS r In th n X job R W S wk Ro (r.who m') m') ∧
      (∀ u, th u = r.who m' → In u m' → XOn r (r.who m') (X u) job (n u) (m' + 1))) →
      CtrUp r ctr a M ∧ ∀ m', a ≤ m' → m' ≤ M → Mapped (r.s m').mem ctr 8 := fun M hMb hMm hF ↦
    ctrUp_feet hl hc0 hm0 hroom (In := In) (n := n)
      (fun u m' hm' h ↦ ⟨hInU u m' (by omega) h, (hKp u m' (by omega) (hInKp u m' h)).2.1⟩)
      (fun m h1 h2 ↦ (hF m h1 h2).1) (fun m q h1 h2 hq hw ↦ wrS_ctr hl hBc hCc h1 (by omega) hq hw)
      (fun m u h1 h2 hu hin ↦ by rw [hu]; exact (hF m h1 h2).2 u hu hin) fun m' q h ↦ hlc m' q (by omega)
  have hc := hG m hmb.le (by omega) fun m' h1 h2 ↦ hGm _ m' h1 h2
  have hc1 : r.who m ≠ th i → CtrUp r ctr a (m + 1) := fun hw ↦ (hG (m + 1) (by omega) le_rfl fun m' h1 h2 ↦ by
    rcases Nat.lt_or_ge m' m with h' | h'
    · exact hGm _ m' h1 h'
    · obtain rfl : m' = m := by omega
      exact hf hw).1
  have hKo : r.who m ≠ th i → ∀ q, KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ WrS r In Kp th n X W S wk B Wo (r.who m) m q := by
    intro hw' q hK hw
    rcases hw with ⟨u, hu, hj, hb | hwa | ⟨m', h1, h2, hwa, -⟩⟩ | ⟨hj, hw | ⟨u, hu, hkj, hb | ⟨m', h1, h2, hwa, -⟩⟩⟩
    · exact hB0 i u m hi (hInKp u m hj) (by rw [hu]; exact hw') q hK hb
    · rw [← hu] at hwa
      exact wrAt_apart hl hc.1 (by rw [hu]; exact Ne.symm hw') hai (hKp u m le_rfl (hInKp u m hj)).1 (Nat.le_refl m)
        (Nat.le_refl m) hwa hK
    · rw [← hu] at hwa
      exact wrAt_apart hl hc.1 (by rw [hu]; exact Ne.symm hw') hai (hKp u m le_rfl (hInKp u m hj)).1 (Nat.le_refl m)
        h2.le hwa hK
    · exact hCo i _ m hi hj hw' q hK hw
    · exact hB0 i u m hi hkj (by rw [hu]; exact hw') q hK hb
    · rw [← hu] at hwa
      exact wrAt_apart hl hc.1 (by rw [hu]; exact Ne.symm hw') hai (hKp u m le_rfl hkj).1 (Nat.le_refl m) h2.le hwa hK
  have hRo : r.who m ≠ th i → ∀ q, SW r (th i) (n i) (X i) W S (wk i) m q →
      ¬ RdS r In th n X job R W S wk Ro (r.who m) m q := by
    intro hw' q hq hR
    rcases hR with ⟨u, hu, hj, hrd⟩ | ⟨hj, hro⟩
    · obtain ⟨m₀, v, b₀, w, h1, h2, hx, hwb, hs⟩ := hq
      rw [hl.ctrX i] at hx
      rw [← hu] at hrd
      exact rdAt_apart hl hc.1 (by rw [hu]; exact Ne.symm hw') (hKp u m le_rfl (hInKp u m hj)).1 (Nat.le_refl m)
        (by omega) h2 hx hwb
        hrd hs
    · exact hCr i _ m hi hj hw' q hq hro
  -- the thread's buffer names no byte of the counter: at the entry by `hBc`, after by its footprint
  have hb0 : BufIn r (th i) m (fun q ↦ ¬ InRange ctr 8 q) := by
    rcases Nat.eq_or_lt_of_le hnm with h | h
    · rw [← h]; exact (hbuf i m hi).mono fun q hq ↦ hBc i q hq
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact (ctr_off (hGm (th i) m' (by omega) (by omega)).1
        fun q hq hw ↦ let ⟨_, _, _, h⟩ := wrS_ctr hl hBc hCc (by omega) (by omega) hq hw; h).2
  exact site_keep_step hl (u := i) ht htr hn ham hc1 (hc.2 m ham (Nat.le_refl m)) hb0 (fun hw ↦ (hf hw).1)
    (fun hw q hq hw' ↦ let ⟨_, _, _, h⟩ := wrS_ctr hl hBc hCc ham hmb hq hw'; h) hKo hRo (hlib i m hi) (hlc m · hmb)
    (hJs (m + 1) (by omega) (by omega)) h0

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

/-- **No other thread reads what drain `i`'s claim's library calls write** (`hnr`): from the footprints at every
move (`site_feet`), those in a drain apart by `rdAt_apart`, those in none by `hCr`. -/
theorem site_noRead (hl : DispLay th X job J R W cell S ctr) {a b : Nat} (hc : CtrUp r ctr a b)
    {In Kp : Nat → Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (hIn : ∀ u m, In u m → a ≤ n u ∧ n u ≤ m ∧ m < b)
    (hfeet : ∀ j m, a ≤ m → m < b →
      FootAt r j m (WrS r In Kp th n X W S wk B Wo j m) (RdS r In th n X job R W S wk Ro j m))
    {i m₀ v b₀ w M n₀ : Nat} {F : BitVec 64 → Prop}
    (hCr : ∀ j k, m₀ < k → k < M → (∀ u, th u = j → ¬ In u k) → j ≠ th i → ∀ q, siteW (X i) W S (wk i) v w q →
      ¬ Ro j k q)
    (ha₀ : a ≤ m₀) (hM : M ≤ b) (hx : XaddAt r (th i) m₀ ctr v b₀) (hwb : w ≤ v + b₀) :
    Lift.NoReadOn r (th i) F (siteW (X i) W S (wk i) v w) n₀ (m₀ + 1) M :=
  noRead_feet fun k h1 h2 hw ↦ ⟨_, _, hfeet (r.who k) k (by omega) (by omega), fun q hq hR ↦ by
    rcases hR with ⟨u, hu, hj, hrd⟩ | ⟨hj, hro⟩
    · rw [← hu] at hrd
      exact rdAt_apart hl hc (by rw [hu]; exact Ne.symm hw) (hIn u k hj).1 (by omega) ha₀ (by omega) hx hwb hrd hq
    · exact hCr _ k (by omega) h2 hj hw q hq hro⟩

end

end ProverAsm.Threads.Pool
