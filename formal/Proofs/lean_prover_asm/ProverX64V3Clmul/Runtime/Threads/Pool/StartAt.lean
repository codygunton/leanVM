import ProverX64V3Clmul.Runtime.Threads.Pool.WindowThm

/-!
# The workers at the next window's start, re-based at `out` (threads, step 2)

`WinEnd` asks `WinStart` at thread 0's arrival `b` at `out`, on the run re-based at `b` (`Run.after`). Its pool part
is `Pool/Carry.lean`'s (`poolAt_after`, `cw_after`, `gs_after`, `h0_after`). This file gives the workers' part from
where each worker stands at `b` (`WPos`, the window's induction):

- `wpos_out`: the pool closed and quiet at `b` (`CW`: no worker joined), a worker's `WPos` at `b` is a walked place
  of its loop there (`Walked0` on the re-based run, with its words `XAt` and its buffer naming only its frame and
  `Bo`), or a path not walked from some `n₀ ≤ b`, not back since (`OffFrom`). The places inside `drain` and on the
  way into or back from it are joined, so `CW` excludes them; a stop entry is the window's stop branch;
- `ParkFeet.after`: a worker's parking premises at horizon 0 on the re-based run, from those on the run at any
  horizon and the array word at `b` (`ParkFeet.arr` gives it up to the horizon);
- `parkStart0_after`, `parkStart0_of_park`, `parkStart0_of_start`: a worker on its parking path since a parking or
  since the window's start, not back since, is on it at `b` re-based (`ParkStart0` on `r.after b`: `PPos.after`, the
  count its base plus the clone it may hold, room 2 left);
- `winStart_out`: `WinStart` at `b`. A worker at a walked place with its words at `b` is walked from there
  (`Walked0` and `XAt` on the re-based run); one on its parking path is there re-based (`ParkStart0`), even at a
  place of the loop's shape (`OffFrom`'s first case asks the words too: a worker holding its clone is not walked);
  one still in its start since the window's start (`StOut`) has the start's statement re-based from premises (the
  start line's re-basing).
-/

/-- **Re-basing twice is re-basing once**: the run from `w`, from its moment `d` on, is the run from `w + d`. -/
theorem ProverAsm.Threads.Run.after_after {L M B G : Type} {A : ProverAsm.Threads.Arch L M B G}
    (r : ProverAsm.Threads.Run A) (w d : Nat) : (r.after w).after d = r.after (w + d) := by
  simp only [ProverAsm.Threads.Run.after, Nat.add_assoc]

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **No stop entry up to `d + m`**: none before `d`, and none before `m` on the run re-based at `d`. -/
theorem noStopBefore_after {T d m : Nat} (h : NoStopBefore r T d) (hm : NoStopBefore (r.after d) T m) :
    NoStopBefore r T (d + m) := fun m' hm' j h1 h2 ↦ by
  rcases Nat.lt_or_ge m' d with h' | h'
  · exact h m' h' j h1 h2
  · have h'' : ¬ StopAt r j (d + (m' - d)) := hm (m' - d) (by omega) j h1 h2
    rwa [show d + (m' - d) = m' by omega] at h''

/-- **Joined stays joined while the worker keeps the pool's words** (`joinedH_next`). -/
theorem joinedH_quiet_run {p : BitVec 64} {i n : Nat} (hlw : WordsOff r p i) (hJ : JoinedH r p i n) :
    ∀ m, n ≤ m → Lift.Quiet r i (WordByte p) n m → JoinedH r p i m := by
  intro m hnm
  induction m, hnm using Nat.le_induction with
  | base => exact fun _ ↦ hJ
  | succ m hnm ih =>
    intro hq
    have hJm := ih fun j h1 h2 ↦ hq j h1 (by omega)
    exact (joinedH_next hlw fun hIS ↦ hq m hnm (by omega) hIS).2 hJm

/-- **Where a worker stands at a wait's end**: with the pool closed and quiet at `d` (`CW`: no worker joined) and no
stop entry of its up to `d`, its `WPos` at `d` is a walked place of its loop (`Walked0` on the run re-based at `d`,
with its words and its buffer naming only its frame and `Bo`), or a path not walked since some `n₀ ≤ d`, not back
since. In `drain`, on the way into it and back from it, the worker is joined (in `drain` by `joinedH_quiet_run`: its
steps there keep the words). -/
theorem wpos_out {k T i d : Nat} {p sp cura q56 cv : BitVec 64} {Bo : BitVec 64 → Prop} (hlw : WordsOff r p i)
    (hi : 1 ≤ i) (hT : i < T) (hcw : CW r p T d) (hns : ∀ n ≤ d, ¬ StopAt r i n)
    (h : WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i d) :
    (Walked0 (lib := lib) (Call := Call) (Spawn := Spawn) k (r.after d) p sp cura q56 i ∧
        XAt (r.after d) i cura cv 0 ∧ BufIn (r.after d) i 0 (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)) ∨
      ∃ n₀ ≤ d, OffFrom k r p sp cura q56 cv Bo i n₀ ∧ ∀ m', n₀ < m' → m' ≤ d → ¬ Back k r i m' := by
  have hnj : ¬ JoinedH r p i d := joinedAny_zero_iff.mp hcw.2.2.2 i hi hT
  cases h with
  | free t s mid ht hr hat hs hrest hb _ hx => exact .inl ⟨.inl ⟨t, s, mid, ht, hr, hat, hs, hrest⟩, hx, hb⟩
  | load t j ht hr hj hw hR h64 hb _ hx => exact .inl ⟨.inr (.inl ⟨t, j, ht, hr, hj, hw, hR, h64⟩), hx, hb⟩
  | join t ht hr hw hrc hra hR hb _ hx => exact .inl ⟨.inr (.inr ⟨t, ht, hr, hw, hrc, hra, hR⟩), hx, hb⟩
  | into _ _ _ _ _ _ _ _ _ _ hJ _ _ _ _ => exact absurd hJ hnj
  | drain n _ hnd _ _ _ _ hJ _ hq _ _ _ _ => exact absurd (joinedH_quiet_run hlw hJ d hnd hq) hnj
  | ret _ _ _ _ _ hJ _ _ => exact absurd hJ hnj
  | stop n₀ hn hst => exact absurd hst (hns n₀ hn)
  | off n₀ hn hfrom hbk _ => exact .inr ⟨n₀, hn, hfrom, hbk⟩

variable {k : Nat} {L : PoolLayout} {rt : Runtime} {i num N : Nat} {sp0 : BitVec 64}
  {Wf : Nat → Nat → BitVec 64 → Prop}

/-- **A place of the parking path, re-based at `b`**: the places are the state's, but the way back's load at 195,
whose history may lie before `b`; re-based, it is `pre := True`. -/
theorem PT.after {k : Nat} {f : PF} {cur wp tb off : BitVec 64} {h : Bool} {pre : Prop} {n₀ m b : Nat}
    {st : MachineState} :
    PT r i k f cur wp tb off h pre n₀ m st → PT (r.after b) i k f cur wp tb off h True 0 0 st
  | .cut j h1 h2 h3 => .cut j h1 h2 h3
  | .ecall h1 h2 h3 h4 h5 h6 => .ecall h1 h2 h3 h4 h5 h6
  | .fut h1 h2 h3 h4 h5 h6 h7 => .fut h1 h2 h3 h4 h5 h6 h7
  | .stop h => .stop h
  | .ud2 h => .ud2 h
  | .back66 h1 h2 h3 => .back66 h1 h2 h3
  | .back195 h1 h2 h3 _ h7 => .back195 h1 h2 h3 (.inl trivial) h7

/-- **Where a worker stands on its parking path at `b`, re-based at `b`** (`ParkStart0`'s `PPos … True 0 0`): the
same place, segment or wait, with the same count's base. -/
theorem PPos.after {k : Nat} {f : PF} {rt : Runtime} {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop}
    {x : Nat} {pre : Prop} {n₀ b : Nat} :
    PPos k r i f rt cur wp tb off F x pre n₀ b → PPos k (r.after b) i f rt cur wp tb off F x True 0 0
  | .seg h t s mid ht hr htb hat hs hrest hc =>
    .seg h t s mid ht hr htb hat hs (fun s' hm ↦ eventually_weaken _ _ _ _ (fun _ hp ↦ hp.after) (hrest s' hm)) hc
  | .here h t ht hr htb hpt hc => .here h t ht hr htb hpt.after hc
  | .wait t ht hmode htb hb hfa hc => .wait t ht hmode htb hb hfa hc

/-- **The parking bytes mapped on the re-based run**, no stop entry before `d`. -/
theorem ParkInv.after {f : PF} {cur wp tb off : BitVec 64} {T d : Nat}
    (I : ParkInv Call r i f rt cur wp tb off T) (hN : NoStopBefore r T d) :
    ParkInv Call (r.after d) i f rt cur wp tb off T where
  mapF m hm := I.mapF (d + m) (noStopBefore_after hN hm)
  len m hm := I.len (d + m) (noStopBefore_after hN hm)
  gen m hm := I.gen (d + m) (noStopBefore_after hN hm)
  mFlag m hm := I.mFlag (d + m) (noStopBefore_after hN hm)
  mCura m hm := I.mCura (d + m) (noStopBefore_after hN hm)
  mCount m hm := I.mCount (d + m) (noStopBefore_after hN hm)
  mPark m hm := I.mPark (d + m) (noStopBefore_after hN hm)
  mErrno m hm := I.mErrno (d + m) (noStopBefore_after hN hm)
  stk m hm := I.stk (d + m) (noStopBefore_after hN hm)

/-- **A worker's parking premises at the next window's start** (`WinStart.hPF0` at `d`), from those at any horizon:
at horizon 0 nothing is asked of the footprints; the rest is static, or the run's at `d` (buffers, the worker's
thread, the library's states, the mappings before the first stop), and the array word at `d`. -/
theorem ParkFeet.after (P : ParkFeet Call k r L rt i num N sp0 Wf) {d : Nat} (hN : NoStopBefore r L.T d)
    (harr : WordAt (Vw r i d) (L.p + BitVec.ofNat 64 576) 8 L.wp.toNat) (Wf' : Nat → Nat → BitVec 64 → Prop) :
    ParkFeet Call k (r.after d) L rt i num 0 sp0 Wf' where
  hp := P.hp
  hlib := P.hlib
  hsys := P.hsys
  herr := P.herr
  hne := P.hne
  hsp := P.hsp
  hns := P.hns
  stops := P.stops
  hLM := P.hLM
  hOA := P.hOA
  hok m := P.hok (d + m)
  hiT := P.hiT
  hY := P.hY
  h0 := bufsOk_run r P.h0 d
  hthr0 := thr_some_run r P.hthr0 d
  hf _ _ h := absurd h (Nat.not_lt_zero _)
  hapS _ _ _ h := absurd h (Nat.not_lt_zero _)
  hapA _ _ _ h := absurd h (Nat.not_lt_zero _)
  hlibA m := P.hlibA (d + m)
  harr0 := harr
  hapC _ _ _ h := absurd h (Nat.not_lt_zero _)
  hcown m := P.hcown (d + m)
  hapCur _ _ _ h := absurd h (Nat.not_lt_zero _)
  hcT := P.hcT
  hI w64 := (P.hI w64).after hN

/-- **The count on the parking path**: its base, plus the clone the path may hold. -/
theorem PPos.cnt {f : PF} {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop} {x : Nat} {pre : Prop} {n₀ m : Nat}
    (P : PPos k r i f rt cur wp tb off F x pre n₀ m) : ∃ h : Bool, Cnt r i cur x h m := by
  cases P with
  | seg h _ _ _ _ _ _ _ _ _ hc => exact ⟨h, hc⟩
  | here h _ _ _ _ _ hc => exact ⟨h, hc⟩
  | wait _ _ _ _ _ _ hc => exact ⟨true, hc⟩

/-- **A worker on its parking path since `n₀`, re-based at `b`** (`ParkStart0` on `r.after b`): from a place of the
path at `n₀`, not on the way back there, with the count's base `x` (room 3) and `ParkHyp` at the horizon `b`, no stop
entry before `b` and no way back from `n₀` up to `b`, the path goes on to `b` (`ppos_run`), where it is a place of the
path re-based (`PPos.after`), the count its base plus the clone it may hold (room 2 left), `CURRENT` the `Thread`
plus 16. -/
theorem parkStart0_after {b n₀ x : Nat} {w64 : BitVec 64} {pre : Prop} (hN : NoStopBefore r L.T b) (hi : 1 ≤ i)
    (hiT : i < L.T) (hnb : n₀ ≤ b) (hbk : ∀ m', n₀ < m' → m' ≤ b → ¬ Back k r i m') (hb0 : ¬ Back k r i n₀)
    (hx : 2 ≤ x) (hx63 : x + 3 < 2 ^ 63)
    (H : ParkHyp Call k r i ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff
      (OffFp L.p (sp0 - 376#64) (ParkWr ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
        BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff)) n₀ L.T b)
    (h0 : PPos k r i ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff
      (OffFp L.p (sp0 - 376#64) (ParkWr ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel),
        BitVec.ofNat 64 (3 * num), w64⟩ rt (L.record i) L.wp (L.tls i).1 L.errnoOff)) x pre n₀ n₀) :
    ParkStart0 k (r.after b) L rt i num sp0 := by
  have hback : ∀ m', n₀ ≤ m' → m' ≤ b → ¬ Back k r i m' := fun m' h1 h2 hb ↦ by
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact hb0 hb
    · exact hbk m' e h2 hb
  have e : n₀ + (b - n₀) = b := by omega
  obtain ⟨hpos, -, hc⟩ := ppos_run H hx (by omega) h0 (b - n₀)
    (fun m' h1 h2 ↦ ⟨hN m' (by omega) i hi hiT, hback m' h1 (by omega)⟩) (by rw [e]; exact hN) (by omega)
  rw [e] at hpos hc
  obtain ⟨h, hcnt⟩ := hpos.cnt
  have := Bool.toNat_le h
  exact ⟨hback b hnb le_rfl, w64, x, hx, hx63, hpos.after, ⟨x + h.toNat, hcnt, by omega, by omega⟩, hc⟩

/-- **A worker on its parking path since a parking at `n₀`, re-based at `b`**: at the parking (69, `OffFrom`'s
second case) with its words (`XAtL`), running with its block (`hpk`), its `ParkHyp` from `ParkFeet` at the horizon
`b` (`ParkFeet.pool`, `parkHyp_of`), the count there its base with room 3 (`XAt`), then `parkStart0_after`. -/
theorem parkStart0_of_park {b n₀ : Nat} (P : ParkFeet Call k r L rt i num b sp0 Wf) (hN : NoStopBefore r L.T b)
    (hi : 1 ≤ i) (hnb : n₀ ≤ b) (hbk : ∀ m', n₀ < m' → m' ≤ b → ¬ Back k r i m')
    (hpk : ∀ n₀ t₀, (r.s n₀).thr i = some t₀ →
      ParkAt k (sp0 - 376#64) L.p (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num))
        t₀.st (Vw r i n₀) →
      t₀.mode = .run ∧ t₀.tb = (L.tls i).1)
    {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀) (hw : WReg k (sp0 - 376#64) L.p 69 t₀.st)
    (hR : WRegs (sp0 - 376#64) (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num))
      t₀.st (Vw r i n₀))
    (h64 : W64 (sp0 - 376#64) t₀.st (Vw r i n₀)) (hX : XAtL r L i n₀) :
    ParkStart0 k (r.after b) L rt i num sp0 := by
  have hpark := offFrom_park (r := r) hw hR h64
  obtain ⟨hr₀, htb⟩ := hpk n₀ t₀ ht₀ hpark
  obtain ⟨hcnt, hc0⟩ := XAtL.park hX
  have H := parkHyp_of (P.pool (reg t₀.st.data .r13) hcnt hc0)
  obtain ⟨x, hx, -, h0, hc, hb0⟩ := park_start H ht₀ hr₀ htb hpark rfl fun m hm ↦ hN m (by omega)
  obtain ⟨-, x', hx', -, h63⟩ := hX
  rw [BitVec.add_sub_cancel] at hx'
  have e : x + false.toNat = x' := hc.2.symm.trans hx'.2
  obtain rfl : x = x' := by simpa using e
  exact parkStart0_after hN hi P.hiT hnb hbk hb0 hx h63 H h0

/-- **A worker on its parking path since the window's start, re-based at `b`** (`ParkStart0` at `0`, its `ParkHyp`
from `ParkFeet` at the horizon `b`), then `parkStart0_after`. -/
theorem parkStart0_of_start {b : Nat} (P : ParkFeet Call k r L rt i num b sp0 Wf) (hN : NoStopBefore r L.T b)
    (hi : 1 ≤ i) (hbk : ∀ m', 0 < m' → m' ≤ b → ¬ Back k r i m') (h : ParkStart0 k r L rt i num sp0) :
    ParkStart0 k (r.after b) L rt i num sp0 :=
  let ⟨hb0, w64, _, hx, hx63, h0, hcnt, hc0⟩ := h
  parkStart0_after hN hi P.hiT (Nat.zero_le b) hbk hb0 hx hx63 (parkHyp_of (P.pool w64 hcnt hc0)) h0

/-- **No worker at a stop entry before `n` on the run re-based at `w`**, from no thread at a stop since `w` up to
`w + n` (`StopBefore`: its set holds every stop entry, an end of the process or else a panic, `PanicStop`). With
`WinEnd`'s stop branch up to `b + 1` this is `winStart_out`'s `hN1`. -/
theorem noStopBefore_of_not {w n T : Nat} (h : ¬ StopBefore r w (w + n)) : NoStopBefore (r.after w) T n :=
  fun m hm i _ _ ⟨t, ht, hst⟩ ↦ h ⟨w + m, by omega, by omega, fun hns ↦ hns i t ht
    (by by_cases he : EndStop lib t.st; exacts [.inl he, .inr ⟨hst, he⟩])⟩

/-- **The pool's words are none of the library's** (`winStart_out`'s `hlw`), on the run re-based at any `w`, as
inside `site_feet`: the pool a live block, image or the threads' own in every state (`WinSetup.poolLive`), the
library in order (`WinSetup.hok`), its contracts (`WinLib.hAC`, `hTh`). -/
theorem wordsOff_of_win {sp0 : Nat → BitVec 64} {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop} {box : Nat → BitVec 64} {Bl : G → BitVec 64 → Nat → Prop}
    {Img Th : BitVec 64 → Prop} (Lb : WinLib lib Call Spawn rt Bl Img Th)
    (U : WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th) (w j : Nat) : WordsOff (r.after w) L.p j :=
  fun m q hq ↦ notOwn_of Lb.hAC U.hok Lb.hTh (Z := fun q ↦ InRange L.p poolBytes q) U.poolLive (w + m) q
    (fg_pool U.hnw (.inl hq))

/-- **A worker still in its start at `b`**: in its start at the window's start (`St`, not at a walked place with its
words there) and not back at its loop since (`Back`). -/
def StOut (k : Nat) (r : Run (arch lib Call Spawn)) (L : PoolLayout) (sp0 : Nat → BitVec 64) (num : Nat → Nat)
    (St : Nat → Prop) (b j : Nat) : Prop :=
  St j ∧ ¬ (Walked0 k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) j ∧ XAtL r L j 0) ∧ ∀ m', 0 < m' → m' ≤ b → ¬ Back k r j m'

/-- **The next window's start at a wait's end `b`** (`WinStart` on `r.after b`, the workers still in their start
`StOut`): from the pool's invariant and `CW` at `b` (`poolAt_after`, `cw_after`, `gs_after`, `h0_after`), no stop
entry up to `b` included (`hN1`: `noStopBefore_of_not` in `WinEnd`'s other branch), the pool's words off the library
(`hlw`: `wordsOff_of_win`), each worker's place at `b` (`WPos`), its parking premises at the horizon `b`
(`ParkFeet`), what its paths not walked leave buffered up to `b` (`OffBuf`), its `Bo` off the pool's words; and from
the window's start its `hPS0` and its starts' facts (`St`). By `wpos_out` each worker at `b`
- stands at a walked place with its words (`Walked0`, `XAtL` re-based);
- or is on its parking path since a parking or since the window's start, and there re-based (`parkStart0_of_park`,
  `parkStart0_of_start`);
- or is still in its start since the window's start (`StOut`): its start's statement re-based (`hS'`) is the start
  line's re-basing (`Start.startSafeAt_after`); the library owning none of its kept bytes, its thread, its frame
  kept and `DTORS` are the window's start's, shifted (`Kb` is indexed by the run's moment: `Kb j (b + m)`).
Its buffer at `b` names only its frame and `Bo` (`wpos_out`, or `OffBuf` on a path not walked). -/
theorem winStart_out {sp0 : Nat → BitVec 64} {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop} {St : Nat → Prop} {Wf : Nat → Nat → BitVec 64 → Prop} {b : Nat}
    (h0 : BufsOk (r.s 0)) (hnone : ∀ j m, L.T ≤ j → ¬ IS r j m)
    (hP : PoolAt r L.p L.T b) (hcw : CW r L.p L.T b) (hN1 : NoStopBefore r L.T (b + 1))
    (hlw : ∀ j, 1 ≤ j → j < L.T → WordsOff r L.p j)
    (hPF : ∀ j, 1 ≤ j → j < L.T → ParkFeet Call k r L rt j (num j) b (sp0 j) Wf)
    (hpk : ∀ j, 1 ≤ j → j < L.T → ∀ n₀ t₀, (r.s n₀).thr j = some t₀ →
      ParkAt k (sp0 j - 376#64) L.p (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) t₀.st (Vw r j n₀) →
      t₀.mode = .run ∧ t₀.tb = (L.tls j).1)
    (hBoW : ∀ j q, 1 ≤ j → j < L.T → Bo j q → ¬ WordByte L.p q)
    (hW : ∀ j, 1 ≤ j → j < L.T →
      WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r L.p (sp0 j - 376#64)
        (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64)
        (Bo j) j b)
    (hob : ∀ j, 1 ≤ j → j < L.T →
      OffBuf k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) j (Bo j) L.T b)
    (hPS0 : ∀ j, 1 ≤ j → j < L.T → ¬ St j →
      ¬ (Walked0 k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) j ∧ XAtL r L j 0) → ParkStart0 k r L rt j (num j) (sp0 j))
    (hSt : ∀ j, St j → 1 ≤ j ∧ j < L.T) (hthr : ∀ j, St j → ((r.s 0).thr j).isSome)
    (hfK : ∀ j, St j → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q → K j q)
    (hD : ∀ i m, St i → DtorsOnce r i m) (hmap : ∀ i m, St i → DtorsMapped r i m)
    (hlib : ∀ i m, St i → ∀ q, (StartK (K i) (L.record i) q ∨ Kb i m q) ∨ DtorsB q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hS' : ∀ j, StOut k r L sp0 num St b j →
      StartIn k (r.after b) L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j) j (OffFs L.p (sp0 j - 376#64) (Bo j))
        fun m ↦ StartRl (K j) (L.record j) (Kb j (b + m))) :
    WinStart lib Call Spawn r L rt k sp0 num Bo K Kb (StOut k r L sp0 num St b) b := by
  have hN : NoStopBefore r L.T b := fun m hm ↦ hN1 m (Nat.lt_succ_of_lt hm)
  -- each worker at `b`: at a walked place with its words and buffer, or on a path not walked since `n₀ ≤ b`
  have hpos := fun j (hj : 1 ≤ j) (hjT : j < L.T) ↦
    wpos_out (hlw j hj hjT) hj hjT hcw (fun n hn ↦ hN1 n (Nat.lt_succ_of_le hn) j hj hjT) (hW j hj hjT)
  have hbuf : ∀ j (hj : 1 ≤ j) (hjT : j < L.T),
      BufIn (r.after b) j 0 (fun q ↦ InRange (wframe (sp0 j - 376#64)) 80 q ∨ Bo j q) := by
    intro j hj hjT
    rcases hpos j hj hjT with ⟨-, -, hB⟩ | ⟨n₀, hn, hfrom, hbk⟩
    · exact hB
    · exact hob j hj hjT n₀ hfrom b hn (fun m' h1 h2 ↦ hbk m' h1 h2.le) (fun m' _ h2 ↦ hN m' h2 j hj hjT) hN le_rfl
  -- a worker not still in its start and not walked at `b` is on its parking path there
  have hpark : ∀ j, 1 ≤ j → j < L.T → ¬ StOut k r L sp0 num St b j →
      ¬ (Walked0 k (r.after b) L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) j ∧ XAtL (r.after b) L j 0) →
      ParkStart0 k (r.after b) L rt j (num j) (sp0 j) := by
    intro j hj hjT hS hW0
    rcases hpos j hj hjT with ⟨hw, hx, -⟩ | ⟨n₀, hn, hfrom, hbk⟩
    · exact absurd ⟨hw, hx⟩ hW0
    · rcases hfrom with ⟨rfl, hW0'⟩ | ⟨t₀, ht₀, hw, hR, h64, -, hX⟩
      · by_cases hs : St j
        · exact absurd ⟨hs, hW0', hbk⟩ hS
        · exact parkStart0_of_start (hPF j hj hjT) hN hj hbk (hPS0 j hj hjT hs hW0')
      · exact parkStart0_of_park (hPF j hj hjT) hN hj hn hbk (hpk j hj hjT) ht₀ hw hR h64 hX
  exact {
    h0 := bufsOk_run r h0 b
    gs := gs_after hcw
    P0 := poolAt_after hP hcw hnone
    cw := cw_after hcw
    hb0e := fun j hj hjT ↦ (hbuf j hj hjT).mono fun q hq hoff ↦ by
      have P := hPF j hj hjT
      rcases (hoff : WordByte L.p q ∨ ¬ (InRange (wframe (sp0 j - 376#64)) 80 q ∨ Bo j q)) with hw | hn
      · rcases hq with hf | hb
        · exact pool_not_frame P.hY.apart (P.hY.lay 0#64).nwP P.hY.nwF (.inl hw) hf
        · exact hBoW j q hj hjT hb hw
      · exact hn hq
    hPF0 := fun j hj hjT Wf' ↦ (hPF j hj hjT).after hN ((hPF j hj hjT).arr le_rfl hN) Wf'
    hPS0 := hpark
    hSt := fun j h ↦ hSt j h.1
    hthr := fun j h ↦ thr_some_run r (hthr j h.1) b
    hS := hS'
    hfK := fun j h ↦ hfK j h.1
    hlib := fun i m h ↦ hlib i (b + m) h.1
    hD := fun i m h ↦ hD i (b + m) h.1
    hmap := fun i m h ↦ hmap i (b + m) h.1 }

end

end ProverAsm.Threads.Pool
