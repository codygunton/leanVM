import ProverX64V3Clmul.Runtime.Threads.Inv.Window

/-!
# WINDOW's `after`: from thread 0's arrival at `out`, while it keeps `Disc`

At the first arrival at `out` (moment `n`) the state is the invariant's: the pool legal, thread 0's buffer off the
tracked bytes, no buffer on another thread's private byte, the library's state in `Lg`, so in order and owning no
byte of `IdleW L` (`WinInst.lgIdle`). From there, while thread 0 keeps `Disc`, each move keeps `AftSt`:

- thread 0's step: `Disc`'s `Quiet` keeps its view of `IdleW L` but for the library's bytes after it, and `OwnKeptAt`
  (F') hands the library none of them, so memory keeps the generation, the entry word and every worker's private
  bytes (`mem_keep`: thread 0's buffer names none before or after);
- a worker's step, free by the pool's legal state: classified (`Gen.pool_move`), its entries on no other thread's
  private byte (`Classified.wr`, `nowPv`), the library's bytes kept by `WinInst.keepIdle`;
- a flush: an entry of a buffer, which names no byte it must not.

So (`after`, WinConcl's clause): the pool stays legal (`Gen.PoolOk`), each worker steps as a free worker does, keeps
off thread 0's bytes (`KeepMine`: `Classified.own`, `ownE`), and its steps are off the library (`WinInst.freeOff`)
and atomic: its view of its private bytes stays over any window in which it does not step (before `n` by the
invariant's frame, `fr_window`; after by `aft_frame`), and no step there reads what its library call writes (the
invariant's `AtomFacts.others` for the workers, `Disc`'s `ReadsOffAt` (R') for thread 0).

What rests on the library's bytes after `out` relies on NO SPAWN AFTER THE POOL'S SETUP (`SpawnOk` keeps no live
block): here no spawn can happen at all, as threads `0 .. T-1` are all there and `ThreadsAt` allows no other.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (Quiet QuietAt Keeps IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

local notation "A" => arch lib Call Spawn

/-- Every state of a run is reachable from its first. -/
theorem run_reach (r : Run A) : ∀ n, Reach A (r.s 0) (r.s n)
  | 0 => .refl _
  | n + 1 => by
    rcases r.next n with hs | hf | ⟨-, -, he⟩
    · exact .tail _ (run_reach r n) hs
    · exact .flush _ (run_reach r n) hf
    · rw [he]; exact run_reach r n

omit [Host] in
/-- A worker's private bytes are bytes idle or starting workers write (`WorkerW`) and of the idle pool's
(`IdleW`), the threads' pointers being distinct. -/
theorem pv_worker {L : PoolLayout} (hinj : ∀ a b, a < L.T → b < L.T → L.tb a = L.tb b → a = b) {i : Nat}
    (h1 : 1 ≤ i) (hi : i < L.T) {x : BitVec 64} (hx : x64Pv L (L.tb i) x) : WorkerW L x ∧ IdleW L x := by
  obtain ⟨i', hi', he, hr⟩ := hx
  obtain rfl := hinj i' i hi' hi he
  have hr' : InRange (L.record i') threadBytes x ∨ InRange (L.tls i').1 (L.tls i').2 x ∨
      InRange ((L.tb i') + L.errnoOff) 4 x ∨ InRange (L.stack i').1 (L.stack i').2 x := by
    rcases hr with hr | hr | hr | ⟨-, hr⟩
    · exact .inr (.inl hr)
    · exact .inr (.inr (.inl hr))
    · exact .inr (.inr (.inr hr))
    · exact .inl (by unfold InRange at hr ⊢; unfold threadBytes; omega)
  exact ⟨.inr (.inr ⟨i', by omega, hi', hr'⟩), .inl (.inr (.inr (.inr ⟨i', by omega, hi', hr'⟩)))⟩

/-- **Memory keeps a byte that thread 0's view keeps** when thread 0's buffer names it neither before nor after. -/
theorem mem_keep (hL : Gen.Laws A x64Rd) {S S' : Sys MachineState DataMem Ent G} {x : BitVec 64}
    (hb : ∀ e ∈ (S.buf 0).flatten, ¬ x64Rd.Names e x) (hb' : ∀ e ∈ (S'.buf 0).flatten, ¬ x64Rd.Names e x)
    (hv : (S'.view A 0).get? x = (S.view A 0).get? x) : S'.mem.get? x = S.mem.get? x := by
  have h1 := Gen.byte_sview hL S 0 x
  have h2 := Gen.byte_sview hL S' 0 x
  rw [Gen.lv_off hb] at h1
  rw [Gen.lv_off hb'] at h2
  exact h2.symm.trans (hv.trans h1)

omit [Host] in
/-- **A step leaves the buffer of another thread that is there.** -/
theorem step_buf_other {L M B : Type} {A' : Arch L M B G} {S S' : Sys L M B G} {w i : Nat} (h : Step A' w S S')
    (hi : i ≠ w) {t : Thr L} (ht : S.thr i = some t) : S'.buf i = S.buf i := by
  cases h with
  | exec => ?_
  | execD => ?_
  | sleep => ?_
  | spurious => ?_
  | resume => ?_
  | wake => rfl
  | spawn k _ _ _ hk =>
    have hik : i ≠ k := fun h ↦ by subst h; rw [hk] at ht; cases ht
    simp [hik]
  all_goals simp [Sys.set, hi]

omit [Host] in
/-- **A step by one of the first `T` threads adds no buffer from `T` on**, when none is there. -/
theorem step_bufT {L M B : Type} {A' : Arch L M B G} {S S' : Sys L M B G} {w T : Nat} (h : Step A' w S S')
    (hw : w < T) (hb : ∀ j, T ≤ j → S.buf j = []) : ∀ j, T ≤ j → S'.buf j = [] := by
  intro j hj
  have hjw : j ≠ w := by omega
  cases h with
  | exec => ?_
  | execD => ?_
  | sleep => ?_
  | spurious => ?_
  | resume => ?_
  | wake => exact hb j hj
  | spawn k =>
    show (if j = k then [] else S.buf j) = []
    split
    · rfl
    · exact hb j hj
  all_goals simp [Sys.set, hjw, hb j hj]

variable (lib Call Spawn) in
/-- **A state after thread 0's arrival at `out`**, as WINDOW's `after` carries it: the pool legal; threads
`0 .. T-1` there and no buffer of another; the library owning no byte of `IdleW L`; thread 0's buffer off the
generation and the entry word; no buffer on another thread's private byte (at the layout's thread pointers); and no
group of a worker's buffer two entries on the same private byte of it. -/
structure AftSt (L : PoolLayout) (C : Gen.Cls MachineState) (P : Gen.Site)
    (St : Nat → (Nat → BitVec 64 → Prop) → Sys MachineState DataMem Ent G → Prop) (S : Sys MachineState DataMem Ent G) :
    Prop where
  pool : Gen.PoolOk A x64Rd C P St S
  thr : ∀ j < P.T, ∃ t, S.thr j = some t
  bufT : ∀ j, P.T ≤ j → S.buf j = []
  idle : NoOwn Call (IdleW L) S.lib
  arr : NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) S.lib
  b0 : ∀ e ∈ (S.buf 0).flatten, ∀ x, x64Rd.Names e x → ¬ Gen.In8 P.gen x ∧ ¬ Gen.In8 P.ent x
  pbuf : ∀ i < P.T, ∀ e ∈ (S.buf i).flatten, ∀ x, x64Rd.Names e x → ∀ j < P.T, j ≠ i → ¬ C.pv (L.tb j) x
  td : ∀ i, 1 ≤ i → i < P.T → ∀ g ∈ S.buf i, Gen.TD x64Rd (C.pv (L.tb i)) g

variable {L : PoolLayout} {C : Gen.Cls MachineState} {P : Gen.Site} {Lc : G → Prop}
  {St : Nat → (Nat → BitVec 64 → Prop) → Sys MachineState DataMem Ent G → Prop}

/-- **A flush keeps `AftSt`, and every worker's view of its private bytes.** -/
theorem aft_flush (hL : Gen.Laws A x64Rd) (hcls : Gen.Classified A x64Rd C P Lc (x64Lw Call L))
    (hSW : Gen.StartsW A x64Rd C P St)
    {S S' : Sys MachineState DataMem Ent G} {w : Nat} (hS : AftSt lib Call Spawn L C P St S) (hok : Call.ok S.lib)
    (htbs : ∀ j, j < P.T → Gen.tbOf S j = L.tb j) (hf : Flush A w S S') :
    AftSt lib Call Spawn L C P St S' ∧ ∀ i, 1 ≤ i → i < P.T → Gen.Agree x64Rd (C.pv (L.tb i)) (S'.view A i) (S.view A i) := by
  have hw : w < P.T := Classical.byContradiction fun h ↦ by
    have hb := hS.bufT w (by omega)
    cases hf with
    | head hne => exact hne hb
    | pass k _ hk => rw [hb] at hk; cases hk
  obtain ⟨hthr', hlib', hbj, hc⟩ := Gen.flush_shape hf
  have hsub := Gen.flush_sub hf
  -- memory changes at most by an entry of thread `w`'s buffer
  have hmem : ∀ x, (∀ e ∈ (S.buf w).flatten, ¬ x64Rd.Names e x) →
      x64Rd.byte S'.mem x = x64Rd.byte S.mem x := by
    intro x hx
    rcases hc with ⟨c, -, -, hm⟩ | ⟨b, g1, e, g2, c, hb, -, hm, -⟩
    · rw [hm]
    · have he : e ∈ (S.buf w).flatten := by rw [hb]; simp
      rw [hm, hL.apply, Gen.lastV_nn (hx e he)]
  have hq : (w = 0 ∨ P.T ≤ w) → Gen.Agree x64Rd (fun x ↦ Gen.In8 P.gen x ∨ Gen.In8 P.ent x) S'.mem S.mem := by
    rintro (rfl | h)
    · exact fun x hx ↦ hmem x fun e he hn ↦ hx.elim (hS.b0 e he x hn).1 (hS.b0 e he x hn).2
    · omega
  have hqv : (w = 0 ∨ P.T ≤ w) → ∀ j, 1 ≤ j → j < P.T →
      Gen.Agree x64Rd (C.pv (Gen.tbOf S j)) S'.mem S.mem := by
    rintro (rfl | h) j h1 hj x hx
    · rw [htbs j hj] at hx; exact hmem x fun e he hn ↦ hS.pbuf 0 hw e he x hn j hj (by omega) hx
    · omega
  have hqr : (w = 0 ∨ P.T ≤ w) → ∀ x, C.roF x → x64Rd.byte S'.mem x = x64Rd.byte S.mem x ∧
      ∀ j < P.T, ∀ e ∈ (S'.buf j).flatten, x64Rd.Names e x → e ∈ (S.buf j).flatten := fun _ x hx ↦ by
    obtain ⟨-, -, -, -, hpw⟩ := hS.pool
    exact ⟨hmem x fun e he hn ↦ (hpw.ro x hx).2 w hw e he hn, fun j _ e he _ ↦ hsub j e he⟩
  refine ⟨⟨Gen.pool_move hL hcls hSW hS.pool (.inr hf) (by rw [hlib']; exact ⟨hok, hS.idle, hS.arr⟩) hq hqv hqr,
    fun j hj ↦ by rw [hthr']; exact hS.thr j hj,
    fun j hj ↦ by rw [hbj j (by omega)]; exact hS.bufT j hj, by rw [hlib']; exact hS.idle,
    by rw [hlib']; exact hS.arr,
    fun e he ↦ hS.b0 e (hsub 0 e he), fun i hi e he ↦ hS.pbuf i hi e (hsub i e he), fun i h1 hi g hg ↦ ?_⟩,
    fun i h1 hi x hx ↦ ?_⟩
  · by_cases hiw : i = w
    · subst hiw
      obtain ⟨g', hg', hs⟩ := (Gen.flush_flat hL hf (hS.td i h1 hi)).1 g hg
      exact Gen.td_sub (hS.td i h1 hi g' hg') hs
    · rw [hbj i hiw] at hg; exact hS.td i h1 hi g hg
  · by_cases hiw : i = w
    · subst hiw
      rcases (Gen.flush_flat hL hf (hS.td i h1 hi)).2 with ⟨hfl, hm, -⟩ | ⟨Pl, e, Q, hfl, hfl', hm, hd⟩
      · rw [Gen.byte_sview hL, Gen.byte_sview hL, hfl, hm]
      · rw [Gen.byte_sview hL, Gen.byte_sview hL, hfl, hfl', hm, hL.apply]
        exact Gen.lv_flush hd hx _
    · rw [Gen.byte_sview hL, Gen.byte_sview hL, hbj i hiw]
      exact Gen.lv_congr _ (hmem x fun e he hn ↦ hS.pbuf w hw e he x hn i hi hiw hx)

/-- **A free worker's step keeps `AftSt`, and the other workers' views of their private bytes**: at a free phase by
`Classified`, in its start by `StartsW.mv` and `hstI` (`WinInst.stIdle`). -/
theorem aft_stepW (hL : Gen.Laws A x64Rd) (hcls : Gen.Classified A x64Rd C P Lc (x64Lw Call L))
    (hSW : Gen.StartsW A x64Rd C P St)
    (hstI : ∀ (S S' : Sys MachineState DataMem Ent G) i H, St i H S → Step A i S S' → Call.ok S.lib →
      NoOwn Call (IdleW L) S.lib → NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) S.lib →
      NoOwn Call (IdleW L) S'.lib ∧ NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) S'.lib)
    (hinj : ∀ a b, a < P.T → b < P.T → L.tb a = L.tb b → a = b)
    (hkeep : ∀ (tb : BitVec 64) (g : G) (s : MachineState) (m : DataMem) (g' : G) (l : MachineState)
      (es : List Ent) (p : Gen.Ph), C.ph s = some p → p.free → Call.ok g → NoOwn Call (IdleW L) g →
      Moves A tb g (s, m) g' (l, es) → NoOwn Call (IdleW L) g')
    (hkeepA : ∀ (tb : BitVec 64) (g : G) (s : MachineState) (m : DataMem) (g' : G) (l : MachineState)
      (es : List Ent) (p : Gen.Ph), C.ph s = some p → p.free → Call.ok g →
      NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) g → Moves A tb g (s, m) g' (l, es) →
      NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) g')
    {S S' : Sys MachineState DataMem Ent G} {w : Nat} (hS : AftSt lib Call Spawn L C P St S) (hok : Call.ok S.lib)
    (hok' : Call.ok S'.lib)
    (h1 : 1 ≤ w) (hw : w < P.T) (htb : ∀ t, S.thr w = some t → t.tb = L.tb w) (hs : Step A w S S') :
    AftSt lib Call Spawn L C P St S' ∧
      ∀ i, 1 ≤ i → i < P.T → i ≠ w → Gen.Agree x64Rd (C.pv (L.tb i)) (S'.view A i) (S.view A i) := by
  obtain ⟨t, ht⟩ := Gen.step_thr hs
  have htw := htb t ht
  obtain ⟨ps, ls, hth, hlg, hpw⟩ := hS.pool
  have hst : t.st = ls w := by
    have := (hth w h1 hw).1; rw [ht, Option.map_some, Option.some.injEq] at this; exact this
  have hpS : ps w ≠ .start → C.ph t.st = some (ps w) := fun hps ↦ by rw [hst]; exact (hth w h1 hw).2.1 hps
  have hsm := hpw.sm w h1 hw t ht
  have hfree := hlg.free w h1 hw
  have hro := hpw.ro_view hL hw hfree
  have hbo : ∀ i < P.T, i ≠ w → S'.buf i = S.buf i := fun i hi hiw ↦
    let ⟨_, hti⟩ := hS.thr i hi; step_buf_other hs hiw hti
  have hthr' : ∀ j < P.T, ∃ t, S'.thr j = some t := fun j hj ↦
    let ⟨_, htj⟩ := hS.thr j hj; let ⟨t', ht', _⟩ := Gen.step_tb hs htj; ⟨t', ht'⟩
  have hnsp : ∀ g l m o, ¬ (A).spawn t.tb S.lib (t.st, S.mem) g (l, m) o := fun g l m o hsp ↦ by
    by_cases hps : ps w = .start
    · exact hSW.sp S ps ls w t ⟨hth, hlg, hpw⟩ h1 hw hps ht _ _ _ _ _ hsp
    · exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hpS hps]; simp)
  have hlibs : NoOwn Call (IdleW L) S'.lib ∧ NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) S'.lib := by
    by_cases hps : ps w = .start
    · obtain ⟨H, hH⟩ := (hth w h1 hw).2.2 hps
      exact hstI S S' w H hH hs hok hS.idle hS.arr
    rcases ProverAsm.Threads.Inv.step_lib hs ht with he | ⟨m, g, l, es, hmv, he⟩ | ⟨g, l, m, o, hsp⟩
    · rw [he]; exact ⟨hS.idle, hS.arr⟩
    · rw [he]; exact ⟨hkeep _ _ _ _ _ _ _ _ (hpS hps) hfree hok hS.idle hmv,
        hkeepA _ _ _ _ _ _ _ _ (hpS hps) hfree hok hS.arr hmv⟩
    · exact absurd hsp (hnsp _ _ _ _)
  obtain ⟨hidle, harr⟩ := hlibs
  have hlw' : x64Lw Call L S'.lib := ⟨hok', hidle, harr⟩
  have hpool : Gen.PoolOk A x64Rd C P St S' :=
    Gen.pool_move hL hcls hSW hS.pool (.inl hs) hlw' (fun h ↦ by omega) (fun h ↦ by omega) fun h ↦ by omega
  -- the move's entries: at a free phase by `Classified`, in the start by `StartsW.mv`
  have hmvF : ∀ g l es, Gen.SD A S S' w t.st g es → Moves A t.tb S.lib (t.st, S.view A w) g (l, es) →
      (S'.thr w).map Thr.st = some l → S'.lib = g →
      (∀ e ∈ es, ∀ x, x64Rd.Names e x → ∀ tb', tb' ≠ t.tb → ¬ C.pv tb' x) ∧ Gen.TD x64Rd (C.pv t.tb) es ∧
      ∀ e ∈ es, (A).now t.st g e = true → ∀ x, x64Rd.Names e x → ∀ tb', ¬ C.pv tb' x := by
    intro g l es hsd hmv hli hlb
    by_cases hps : ps w = .start
    · obtain ⟨H, hH⟩ := (hth w h1 hw).2.2 hps
      have M := hSW.mv S S' ps ls w t g l es H ⟨hth, hlg, hpw⟩ h1 hw hH ht hs hsd hmv hli
      exact ⟨M.wr, M.td, M.now⟩
    exact ⟨hcls.wr _ _ _ _ _ _ _ _ (hpS hps) hsm hro hmv, hcls.td _ _ _ _ _ _ _ _ (hpS hps) hsm hro hmv,
      fun e _ hnow x hn tb' ↦ hcls.nowPv t.st g e x tb' (hlb ▸ hlw') (by rw [hpS hps]; simp) hnow hn⟩
  -- the others' thread pointers are not thread `w`'s
  have hne : ∀ j < P.T, j ≠ w → L.tb j ≠ t.tb := fun j hj hjw h ↦ hjw (hinj j w hj hw (htw ▸ h))
  have hb0 : S'.buf 0 = S.buf 0 := hbo 0 (by omega) (by omega)
  rcases Gen.step_shape_lib hs ht with ⟨hm, hb, -, -⟩ | ⟨g, l, es, hd, hmv, hm, hb, hbj, hli, -, hlb, -⟩ |
      ⟨g, l, es, hb00, hmv, hm, hb, hbj, hli, -, hlb, -⟩ | ⟨g, l, m, o, hsp⟩
  · -- modes only
    refine ⟨⟨hpool, hthr', fun j hj ↦ by rw [hb]; exact hS.bufT j hj, hidle, harr, by rw [hb]; exact hS.b0,
      by rw [hb]; exact hS.pbuf, by rw [hb]; exact hS.td⟩, fun i _ _ _ x _ ↦ ?_⟩
    simp only [Sys.view, hm, hb]
  · -- a buffered step: its entries that land at once name no private byte, the rest join its buffer
    obtain ⟨hwrE, htdE, hnowE⟩ := hmvF g l es ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv hli hlb
    have hnew : ∀ e ∈ (S'.buf w).flatten, e ∈ (S.buf w).flatten ∨ e ∈ es := by
      intro e he; rw [hb] at he; split at he
      · exact .inl he
      · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.mem_append] at he
        exact he.imp id fun h ↦ (List.mem_filter.mp h).1
    refine ⟨⟨hpool, hthr', step_bufT hs hw hS.bufT, hidle, harr, by rw [hb0]; exact hS.b0,
      fun i hi e he x hn j hj hji ↦ ?_, fun i h1' hi g hg ↦ ?_⟩, fun i _ hi hiw x hx ↦ ?_⟩
    · by_cases hiw : i = w
      · subst hiw
        rcases hnew e he with he | he
        · exact hS.pbuf i hi e he x hn j hj hji
        · exact hwrE e he x hn (L.tb j) (hne j hj hji)
      · rw [hbo i hi hiw] at he; exact hS.pbuf i hi e he x hn j hj hji
    · by_cases hiw : i = w
      · subst hiw
        rw [hb] at hg; split at hg
        · exact hS.td i h1' hi g hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact hS.td i h1' hi g hg
          · rw [List.mem_singleton.mp hg, ← htw]
            exact Gen.td_sub htdE List.filter_sublist
      · rw [hbo i hi hiw] at hg; exact hS.td i h1' hi g hg
    · rw [Gen.byte_sview hL, Gen.byte_sview hL, hbo i hi hiw]
      refine Gen.lv_congr _ ?_
      rw [hm, Gen.byte_view hL]
      exact Gen.landed_lv (fun e he hnow hn ↦ hnowE e he hnow x hn (L.tb i) hx) _
  · -- a step on memory: every entry names no other thread's private byte, its buffer empty after
    have hv : S.view A w = S.mem := by simp [Sys.view, hb00, Arch.view]
    obtain ⟨hwrE, -, -⟩ := hmvF g l es ⟨hbj, .inr ⟨hb00, hm, hb⟩⟩ (hv ▸ hmv) hli hlb
    refine ⟨⟨hpool, hthr', step_bufT hs hw hS.bufT, hidle, harr, by rw [hb0]; exact hS.b0,
      fun i hi e he x hn j hj hji ↦ ?_, fun i h1' hi g hg ↦ ?_⟩, fun i _ hi hiw x hx ↦ ?_⟩
    · by_cases hiw : i = w
      · subst hiw; rw [hb] at he; simp at he
      · rw [hbo i hi hiw] at he; exact hS.pbuf i hi e he x hn j hj hji
    · by_cases hiw : i = w
      · subst hiw; rw [hb] at hg; simp at hg
      · rw [hbo i hi hiw] at hg; exact hS.td i h1' hi g hg
    · rw [Gen.byte_sview hL, Gen.byte_sview hL, hbo i hi hiw]
      refine Gen.lv_congr _ ?_
      rw [hm, Gen.byte_view hL]
      exact Gen.lv_off (fun e he hn ↦ hwrE e he x hn (L.tb i) (hne i hi hiw) hx) _
  · exact absurd hsp (hnsp _ _ _ _)

/-- **Thread 0's step, keeping `Disc`, keeps `AftSt`, and every worker's view of its private bytes**: its view keeps
`IdleW L` (`Quiet`), the library takes none of it (`OwnKeptAt`), so memory keeps the generation, the entry word and
the workers' private bytes, which its buffer names neither before nor after; the read-only bytes a free worker reads
are in `IdleW L` or the array's pointer and length, which it keeps too (`ArrKeptAt`). -/
theorem aft_step0 (hL : Gen.Laws A x64Rd) (hcls : Gen.Classified A x64Rd C P Lc (x64Lw Call L))
    (hSW : Gen.StartsW A x64Rd C P St) (hpv : C.pv = x64Pv L)
    (hroI : ∀ x, C.roF x → IdleW L x ∨ InRange (L.p + BitVec.ofNat 64 poolWorkers) 16 x)
    (hT : P.T = L.T) (hg : P.gen = L.p) (he : P.ent = L.p + BitVec.ofNat 64 poolEntry)
    (hinj : ∀ a b, a < P.T → b < P.T → L.tb a = L.tb b → a = b) (h0T : 0 < P.T) {r : Run A} {j : Nat}
    (hS : AftSt lib Call Spawn L C P St (r.s j)) (htbs : ∀ k, k < P.T → Gen.tbOf (r.s j) k = L.tb k)
    (hs : Step A 0 (r.s j) (r.s (j + 1))) (hQ : QuietAt r 0 (IdleW L) j)
    (hF : OwnKeptAt lib Call Spawn r L j) (hA : ArrKeptAt lib Call Spawn r L j) (hok' : Call.ok (r.s (j + 1)).lib) :
    AftSt lib Call Spawn L C P St (r.s (j + 1)) ∧
      ∀ i, 1 ≤ i → i < P.T → Gen.Agree x64Rd (C.pv (L.tb i)) ((r.s (j + 1)).view A i) ((r.s j).view A i) := by
  have hidle : NoOwn Call (IdleW L) (r.s (j + 1)).lib := fun q hq ↦ hF q hq (hS.idle q hq)
  have hbo : ∀ i < P.T, i ≠ 0 → (r.s (j + 1)).buf i = (r.s j).buf i := fun i hi hi0 ↦
    let ⟨_, hti⟩ := hS.thr i hi; step_buf_other hs hi0 hti
  have hpvI : ∀ i, 1 ≤ i → i < P.T → ∀ x, C.pv (L.tb i) x → IdleW L x := fun i h1 hi x hx ↦ by
    rw [hpv] at hx
    exact (pv_worker (fun a b ha hb ↦ hinj a b (hT ▸ ha) (hT ▸ hb)) h1 (hT ▸ hi) hx).2
  have hgI : ∀ x, Gen.In8 P.gen x → IdleW L x := fun x hx ↦ .inl (.inl (by rw [hg] at hx; exact hx))
  have heI : ∀ x, Gen.In8 P.ent x → IdleW L x := fun x hx ↦ .inl (.inr (.inl (by rw [he] at hx; exact hx)))
  -- an entry thread 0's step adds names no byte of `IdleW L`
  have hnew : ∀ e ∈ ((r.s (j + 1)).buf 0).flatten, ∀ x, x64Rd.Names e x →
      e ∈ ((r.s j).buf 0).flatten ∨ ¬ IdleW L x := by
    intro e he' x hn
    rcases hQ.2 e he' with h | h
    · exact .inl h
    · obtain ⟨y, hy, rfl⟩ := hn
      exact .inr (h y hy)
  have hb0' : ∀ e ∈ ((r.s (j + 1)).buf 0).flatten, ∀ x, x64Rd.Names e x →
      ¬ Gen.In8 P.gen x ∧ ¬ Gen.In8 P.ent x := fun e he' x hn ↦ by
    rcases hnew e he' x hn with h | h
    · exact hS.b0 e h x hn
    · exact ⟨fun hx ↦ h (hgI x hx), fun hx ↦ h (heI x hx)⟩
  have hpb0 : ∀ e ∈ ((r.s (j + 1)).buf 0).flatten, ∀ x, x64Rd.Names e x → ∀ k < P.T, k ≠ 0 →
      ¬ C.pv (L.tb k) x := fun e he' x hn k hk hk0 hx ↦ by
    rcases hnew e he' x hn with h | h
    · exact hS.pbuf 0 h0T e h x hn k hk hk0 hx
    · exact h (hpvI k (by omega) hk x hx)
  -- memory keeps a byte of `IdleW L` that thread 0's buffer names neither before nor after
  have hnm : ∀ x, IdleW L x → (∀ e ∈ ((r.s j).buf 0).flatten, ¬ x64Rd.Names e x) →
      (∀ e ∈ ((r.s (j + 1)).buf 0).flatten, ¬ x64Rd.Names e x) →
      x64Rd.byte (r.s (j + 1)).mem x = x64Rd.byte (r.s j).mem x := fun x hx hb hb' ↦
    mem_keep hL hb hb' (hQ.1 x ⟨hx, hidle x hx⟩)
  have hq : (0 = 0 ∨ P.T ≤ 0) →
      Gen.Agree x64Rd (fun x ↦ Gen.In8 P.gen x ∨ Gen.In8 P.ent x) (r.s (j + 1)).mem (r.s j).mem := by
    intro _ x hx
    rcases hx with hx | hx
    · exact hnm x (hgI x hx) (fun e h hn ↦ (hS.b0 e h x hn).1 hx) (fun e h hn ↦ (hb0' e h x hn).1 hx)
    · exact hnm x (heI x hx) (fun e h hn ↦ (hS.b0 e h x hn).2 hx) (fun e h hn ↦ (hb0' e h x hn).2 hx)
  have hqv : (0 = 0 ∨ P.T ≤ 0) → ∀ k, 1 ≤ k → k < P.T →
      Gen.Agree x64Rd (C.pv (Gen.tbOf (r.s j) k)) (r.s (j + 1)).mem (r.s j).mem := fun _ k h1 hk x hx ↦ by
    rw [htbs k hk] at hx
    exact hnm x (hpvI k h1 hk x hx) (fun e h hn ↦ hS.pbuf 0 h0T e h x hn k hk (by omega) hx)
      (fun e h hn ↦ hpb0 e h x hn k hk (by omega) hx)
  have hqr : (0 = 0 ∨ P.T ≤ 0) → ∀ x, C.roF x → x64Rd.byte (r.s (j + 1)).mem x = x64Rd.byte (r.s j).mem x ∧
      ∀ i < P.T, ∀ e ∈ ((r.s (j + 1)).buf i).flatten, x64Rd.Names e x → e ∈ ((r.s j).buf i).flatten :=
    fun _ x hx ↦ by
      obtain ⟨-, -, -, -, hpw⟩ := hS.pool
      have hb : ∀ e ∈ ((r.s j).buf 0).flatten, ¬ x64Rd.Names e x := fun e he ↦ (hpw.ro x hx).2 0 h0T e he
      have hnew' : ∀ e ∈ ((r.s (j + 1)).buf 0).flatten, x64Rd.Names e x → e ∈ ((r.s j).buf 0).flatten := by
        intro e he' hn
        rcases hroI x hx with hI | hI
        · exact (hnew e he' x hn).resolve_right fun h ↦ h hI
        · rcases hA.1.2 e he' with h | h
          · exact h
          · obtain ⟨y, hy, rfl⟩ := hn; exact absurd hI (h y hy)
      have hb' : ∀ e ∈ ((r.s (j + 1)).buf 0).flatten, ¬ x64Rd.Names e x := fun e he hn ↦ hb e (hnew' e he hn) hn
      refine ⟨?_, fun i hi e he hn ↦ ?_⟩
      · rcases hroI x hx with hI | hI
        · exact hnm x hI hb hb'
        · exact mem_keep hL hb hb' (hA.1.1 x ⟨hI, hA.2 x hI⟩)
      · by_cases hi0 : i = 0
        · subst hi0; exact hnew' e he hn
        · rwa [hbo i hi hi0] at he
  refine ⟨⟨Gen.pool_move hL hcls hSW hS.pool (.inl hs) ⟨hok', hidle, hA.2⟩ hq hqv hqr, fun k hk ↦ ?_,
    step_bufT hs h0T hS.bufT, hidle, hA.2, hb0',
    fun i hi e he' x hn k hk hki ↦ ?_, fun i h1 hi g hg' ↦ ?_⟩, fun i h1 hi x hx ↦ ?_⟩
  · obtain ⟨_, htk⟩ := hS.thr k hk
    obtain ⟨t', ht', -⟩ := Gen.step_tb hs htk
    exact ⟨t', ht'⟩
  · by_cases hi0 : i = 0
    · subst hi0; exact hpb0 e he' x hn k hk hki
    · rw [hbo i hi hi0] at he'; exact hS.pbuf i hi e he' x hn k hk hki
  · rw [hbo i hi (by omega)] at hg'; exact hS.td i h1 hi g hg'
  · rw [Gen.byte_sview hL, Gen.byte_sview hL, hbo i hi (by omega)]
    exact Gen.lv_congr _ (hnm x (hpvI i h1 hi x hx) (fun e h hn ↦ hS.pbuf 0 h0T e h x hn i hi (by omega) hx)
      (fun e h hn ↦ hpb0 e h x hn i hi (by omega) hx))

/-! ## A free worker's step on its own view -/

omit [Host] in
/-- **A free worker's move leaves the tracked bytes** on the memory it sees, when a locked step there sees the entry
word closed (the pool's legal state): an idle or starting worker's entries name none, and a gated one cannot join. -/
theorem free_trk {L' M B : Type} {A' : Arch L' M B G} {R : Gen.Rd M B} {C' : Gen.Cls L'} (hL : Gen.Laws A' R)
    {p : Gen.Ph} {s l : L'} {m : M} {es : List B} (h : Gen.Ev A' R C' P p s m l es) (hf : p.free)
    (hc : A'.direct s → Gen.Closed (Gen.wd (R.byte m) P.ent)) {x : BitVec 64} (hx : P.Trk x) :
    R.byte (A'.view m es) x = R.byte m x := by
  have hoff : Gen.Off R P.Trk es → R.byte (A'.view m es) x = R.byte m x := fun ho ↦ by
    rw [Gen.byte_view hL]; exact Gen.lv_off (fun e he hn ↦ ho e he x hn hx) _
  cases p with
  | start => exact h.elim
  | idle => obtain ⟨-, ho, -⟩ := h; exact hoff ho
  | gated =>
    obtain ⟨-, ⟨-, ho | ⟨-, hag⟩⟩ | ⟨-, hd, hnc, -⟩⟩ := h
    · exact hoff ho
    · exact hag x hx
    · exact absurd (hc hd) hnc
  | _ => simp [Gen.Ph.free] at hf

/-- An entry of a library call that lands at once names only bytes the library owns after it. -/
theorem now_own {l : MachineState} {g : G} {e : Ent} {q : BitVec 64} (h : (A).now l g e = true)
    (hn : x64Rd.Names e q) : Call.own g q := by
  obtain ⟨y, hy, rfl⟩ := hn
  simp only [arch, decide_eq_true_eq] at h
  exact h.2.2 y hy

/-- **A free worker's step on its own view**: a byte that the library does not own after the step, and that every
move of the worker leaves on the memory it sees (memory, for a locked step), stays on its view. -/
theorem worker_view (hL : Gen.Laws A x64Rd) (hcls : Gen.Classified A x64Rd C P Lc (x64Lw Call L)) {S S' : Sys MachineState DataMem Ent G}
    {w : Nat} {t : Thr MachineState} (ht : S.thr w = some t) {p : Gen.Ph} (hp : C.ph t.st = some p)
    (hsm : Gen.SmAg x64Rd C t.tb (S.view A w) t.st) (hro : Gen.RoAg x64Rd C (C.roOf p) (S.view A w))
    (hs : Step A w S S') {q : BitVec 64}
    (hq : ∀ g m l es, Gen.SmAg x64Rd C t.tb m t.st → Gen.RoAg x64Rd C (C.roOf p) m →
      Moves A t.tb S.lib (t.st, m) g (l, es) →
      ((A).direct t.st → m = S.mem) → ¬ Call.own g q → x64Rd.byte ((A).view m es) q = x64Rd.byte m q)
    (ho : ¬ Call.own S'.lib q) : (S'.view A w).get? q = (S.view A w).get? q := by
  have hsv : ∀ (t' : Thr MachineState) (m : DataMem) (b : List (List Ent)) (g : G),
      (S.set w t' m b g).view A w = (A).view m b.flatten := fun _ _ _ _ ↦ by simp [Sys.view, Sys.set]
  have hv0 : S.buf w = [] → S.view A w = S.mem := fun hb ↦ by simp [Sys.view, hb, Arch.view]
  cases hs with
  | @exec _ g l es ht' _ _ _ _ hd hmv _ =>
    rw [ht] at ht'; cases ht'
    have ho' : ¬ Call.own g q := ho
    -- the entries that land at once name bytes the library owns after, so not `q`
    have hnq : ∀ e ∈ es, (A).now t.st g e = true → ¬ x64Rd.Names e q := fun e _ hn hne ↦ ho' (now_own hn hne)
    have hes := hq g _ l es hsm hro hmv (fun h ↦ absurd h hd) ho'
    rw [Gen.byte_view hL] at hes
    rw [hsv]
    change x64Rd.byte _ q = x64Rd.byte (S.view A w) q
    rw [Gen.byte_sview hL S w q, Gen.byte_view hL q _ ((A).view S.mem _), Gen.byte_view hL q _ S.mem,
      Gen.landed_lv hnq]
    split
    · rfl
    · rw [List.flatten_append, Gen.lv_append, List.flatten_singleton, Gen.held_lv hnq, ← Gen.byte_sview hL S w q]
      exact hes
  | execD ht' _ _ _ hb _ hmv hv =>
    rw [ht] at ht'; cases ht'
    rw [hsv, hv0 hb, ← hv]
    exact hq _ _ _ _ (hv0 hb ▸ hsm) (hv0 hb ▸ hro) hmv (fun _ ↦ rfl) ho
  | sleep ht' _ hb _ _ =>
    rw [hsv, hv0 hb]; rfl
  | wake W R ht' _ hb _ hmv hv _ _ _ =>
    rw [ht] at ht'; cases ht'
    show ((A).view _ (S.buf w).flatten).get? q = _
    rw [hv0 hb, hb, ← hv]
    exact hq _ _ _ _ (hv0 hb ▸ hsm) (hv0 hb ▸ hro) hmv (fun _ ↦ rfl) ho
  | spurious ht' _ => rw [hsv]; rfl
  | resume ht' _ hb hmv hv =>
    rw [ht] at ht'; cases ht'
    rw [hsv, hv0 hb, ← hv]
    exact hq _ _ _ _ (hv0 hb ▸ hsm) (hv0 hb ▸ hro) hmv (fun _ ↦ rfl) ho
  | spawn j ht' _ _ _ hsp =>
    rw [ht] at ht'; cases ht'
    exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hp]; simp)

/-- **A free worker's step keeps a set `M` of bytes off its own bytes and the entry word** on its view (but the
library's after it), and adds no entry naming one to its buffer. -/
theorem keep_step (hL : Gen.Laws A x64Rd) (hcls : Gen.Classified A x64Rd C P Lc (x64Lw Call L)) {M : BitVec 64 → Prop}
    (hown : ∀ tb x, C.own tb x → ¬ M x) (hent : ∀ x, Gen.In8 P.ent x → ¬ M x)
    {S S' : Sys MachineState DataMem Ent G} {w : Nat} {t : Thr MachineState} (ht : S.thr w = some t) {p : Gen.Ph}
    (hp : C.ph t.st = some p) (hsm : Gen.SmAg x64Rd C t.tb (S.view A w) t.st)
    (hro : Gen.RoAg x64Rd C (C.roOf p) (S.view A w)) (hf : p.free) (hs : Step A w S S') :
    (∀ q, M q → ¬ Call.own S'.lib q → (S'.view A w).get? q = (S.view A w).get? q) ∧
      ∀ e ∈ (S'.buf w).flatten, e ∈ (S.buf w).flatten ∨ ∀ y ∈ e.bytes, ¬ M y.1 := by
  refine ⟨fun q hM ho ↦ worker_view hL hcls ht hp hsm hro hs (fun g m l es hsm' hro' hmv _ hog ↦ ?_) ho,
    fun e he ↦ ?_⟩
  · rw [Gen.byte_view hL]
    refine Gen.lv_off (fun e he hn ↦ ?_) _
    by_cases hnw : (A).now t.st g e = true
    · exact hog (now_own hnw hn)
    · have he' : e ∈ (A).held t.st g es := List.mem_filter.mpr ⟨he, by simpa using hnw⟩
      rcases hcls.ownE _ _ _ _ _ _ _ _ hp hsm' hro' hf hmv e he' q hn with h | h
      · exact hown _ _ h hM
      · exact hent _ h hM
  · rcases Gen.step_shape hs ht with ⟨-, hb, -⟩ | ⟨g, l, es, hd, hmv, -, hb, -⟩ | ⟨g, l, es, -, -, -, hb, -⟩ |
        ⟨g, l, m, o, hsp⟩
    · rw [hb] at he; exact .inl he
    · rw [hb] at he
      split at he
      · exact .inl he
      · rw [List.flatten_append, List.flatten_singleton, List.mem_append] at he
        refine he.imp id fun he y hy ↦
          hown _ _ (hcls.own _ _ _ _ _ _ _ _ hp hsm hro hf hd hmv e he y.1 ⟨y, hy, rfl⟩)
    · rw [hb] at he; simp at he
    · exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hp]; simp)

/-- **A worker at the pool's legal state is at a free phase or in its start.** -/
theorem pool_ph {S : Sys MachineState DataMem Ent G} (hp : Gen.PoolOk A x64Rd C P St S) {i : Nat} (h1 : 1 ≤ i)
    (hi : i < P.T) {t : Thr MachineState} (ht : S.thr i = some t) :
    (∃ p, C.ph t.st = some p ∧ p.free) ∨ ∃ H, St i H S := by
  obtain ⟨ps, ls, hth, hlg, -⟩ := hp
  by_cases hps : ps i = .start
  · exact .inr ((hth i h1 hi).2.2 hps)
  have h := (hth i h1 hi).1
  rw [ht, Option.map_some, Option.some.injEq] at h
  exact .inl ⟨ps i, by rw [h]; exact (hth i h1 hi).2.1 hps, hlg.free i h1 hi⟩

/-! ## Along the run, from the arrival at `out` -/

/-- **The bytes of the idle pool that thread 0 reads between two dispatches** (the rely `StepMine` is widened by):
the generation, `Pool::entry`, and the read-only words that only the threads' code reads (`ThreadRo`). No idle
worker writes them. -/
def IdleRo (L : PoolLayout) (q : BitVec 64) : Prop :=
  InRange L.p 8 q ∨ InRange (L.p + BitVec.ofNat 64 poolEntry) 8 q ∨ ThreadRo q

variable (lib Call Spawn) in
/-- **The idle facts `Id` of thread 0's view, kept by every move** (owed, one step): at `S0`; before `out`, from a
state of the invariant; after it, from `AftSt`, by a flush or another thread's step, and by thread 0's step when it
keeps its view of `IdleW L` but for the library's bytes (`QuietAt`'s first half, which `Disc` gives): the workers,
idle or parked, keep their own `SCRATCH`, records, numbers and parker words, and a spawn sets them. -/
structure IdleInst (L : PoolLayout) (C : Gen.Cls MachineState) (P : Gen.Site)
    (St : Nat → (Nat → BitVec 64 → Prop) → Sys MachineState DataMem Ent G → Prop) (S0 : Sys MachineState DataMem Ent G)
    (Prog : Nat → BitVec 64 → MachineState → MachineState → DataMem → (BitVec 64 → Prop) → Prop → Prop)
    (PostC : Nat → DataMem → Prop) (Lg : G → Prop) (Id : DataMem → Prop) : Prop where
  idle0 : Id (S0.view A 0)
  pre : ∀ S S' i, Gen.Inv A x64Rd C P (S0.view A 0) Prog PostC Call.own St S → Lg S.lib →
    (Flush A i S S' ∨ (Step A i S S' ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) →
    Id (S.view A 0) → Id (S'.view A 0)
  aft : ∀ S S' i, AftSt lib Call Spawn L C P St S → (Flush A i S S' ∨ Step A i S S') →
    (i = 0 → Step A i S S' → Keeps (fun q ↦ IdleW L q ∧ ¬ Call.own S'.lib q) (S.view A 0) (S'.view A 0)) →
    Id (S.view A 0) → Id (S'.view A 0)

section
variable {S0 : Sys MachineState DataMem Ent G} {out : Int64} {I : MachineState → Prop}
  {Post : DataMem → Prop} {As : List Int64}
  {Prog : Nat → BitVec 64 → MachineState → MachineState → DataMem → (BitVec 64 → Prop) → Prop → Prop} {PostC : Nat → DataMem → Prop} {Lg : G → Prop}
  {Bk : G → BitVec 64 → Nat → Prop}
  {rt : Runtime}
  (hX : X64Inst lib Call Spawn L C P out Lg) (hW : WinInst lib Call Spawn L S0 out I Post As C P Prog PostC Lg Bk St)
  (hTA : ThreadsAt lib Call Spawn L S0) (hSO : SpawnOk Call Spawn rt L) {r : Run (arch lib Call Spawn)}
  (h0 : r.s 0 = S0)
include hX hTA h0

/-- In every state of the run, a thread is one of the first `T`, at its layout's thread pointer. -/
theorem thr_bnd {m i : Nat} {t : Thr MachineState} (ht : (r.s m).thr i = some t) : i < P.T ∧ t.tb = L.tb i := by
  have := hTA.1 _ (h0 ▸ run_reach r m) i t ht
  rw [hX.T]; exact this

include hW

/-- **At the first arrival at `out`, `AftSt`**, and the threads' pointers distinct. -/
theorem aft_start {n : Nat} (hn : NotOut lib Call Spawn r out 0 n)
    (hat : ∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) :
    AftSt lib Call Spawn L C P St (r.s n) ∧ (∀ a b, a < P.T → b < P.T → L.tb a = L.tb b → a = b) ∧ 0 < P.T := by
  have hiv := win_inv hX hW h0 hn
  obtain ⟨t0, ht0, hpc⟩ := hat
  have hI := hiv n le_rfl
  have hph := hW.outPh _ t0 hI ht0 hpc
  obtain ⟨-, -, -, -, -, -, -, hoff0, -, -⟩ := Gen.inv_out hW.claims hX.laws hI ht0 hph
  obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, hbT, -, -, -, -, hpr, -⟩ := hI
  have hT0 : 0 < P.T := (thr_bnd hX hTA h0 ht0).1
  have hex : ∀ j < P.T, ∃ t, (r.s n).thr j = some t := fun j hj ↦
    Gen.thr_some (s := ms j) (by rw [hthr j]; simp [hj])
  have htb : ∀ j < P.T, Gen.tbOf (r.s n) j = L.tb j := fun j hj ↦ by
    obtain ⟨t, ht⟩ := hex j hj
    rw [Gen.tbOf_some ht, (thr_bnd hX hTA h0 ht).2]
  refine ⟨⟨Gen.inv_poolOk hW.claims hX.laws hX.cls (hiv n le_rfl) ht0 hph, hex, hbT,
    (hW.lgIdle _ (win_invL hX hW h0 hn n le_rfl).2).2,
    (hX.cls.lw _ (win_invL hX hW h0 hn n le_rfl).2).2.2,
    fun e he x hn ↦ ⟨fun h ↦ hoff0 e he x hn (Gen.Site.trk_gen h), fun h ↦ hoff0 e he x hn (Gen.Site.trk_ent h)⟩,
    fun i hi e he x hn j hj hji ↦ by rw [← htb j hj]; exact hpr.buf i hi e he x hn j hj hji,
    fun i _ hi g hg ↦ by rw [← htb i hi]; exact hpr.td i hi g hg⟩, fun a b ha hb he ↦ ?_, hT0⟩
  by_contra hne
  exact hpr.dtb a b ha hb hne (by rw [htb a ha, htb b hb, he])

include hSO

/-- **Each move from the arrival at `out`, while thread 0 keeps `Disc`, keeps `AftSt`**, and each worker's view of
its private bytes when it does not step. -/
theorem aft_move {n k : Nat} (hD : Disc lib Call Spawn r L n k)
    (hinj : ∀ a b, a < P.T → b < P.T → L.tb a = L.tb b → a = b) (hT0 : 0 < P.T) {m : Nat} (hnm : n ≤ m)
    (hmk : m < k) (hS : AftSt lib Call Spawn L C P St (r.s m)) :
    AftSt lib Call Spawn L C P St (r.s (m + 1)) ∧ ∀ i, 1 ≤ i → i < P.T → ¬ IS r i m →
      Gen.Agree x64Rd (C.pv (L.tb i)) ((r.s (m + 1)).view A i) ((r.s m).view A i) := by
  have hok := ok_along hSO r (by rw [h0]; exact (hW.lgIdle _ hW.lg0).1) m
  have hok1 := ok_along hSO r (by rw [h0]; exact (hW.lgIdle _ hW.lg0).1) (m + 1)
  have htbs : ∀ j, j < P.T → Gen.tbOf (r.s m) j = L.tb j := fun j hj ↦
    let ⟨_, htj⟩ := hS.thr j hj; by rw [Gen.tbOf_some htj, (thr_bnd hX hTA h0 htj).2]
  rcases r.next m with hs | hf | ⟨-, -, he⟩
  · obtain ⟨t, ht⟩ := Gen.step_thr hs
    have hw := (thr_bnd hX hTA h0 ht).1
    by_cases hw0 : r.who m = 0
    · have hIS : IS r 0 m := ⟨hw0, hw0 ▸ hs⟩
      obtain ⟨h1, h2⟩ := aft_step0 hX.laws hX.cls hW.startsW hX.pv hX.roF hX.T hX.words.1 hX.words.2.2.1 hinj hT0 hS
        htbs
        hIS.2 (hD.1 m hnm hmk hIS) (hD.2.2.2 m hnm hmk hIS).1 (hD.2.2.2 m hnm hmk hIS).2.2 hok1
      exact ⟨h1, fun i h1' hi _ ↦ h2 i h1' hi⟩
    · obtain ⟨h1, h2⟩ := aft_stepW hX.laws hX.cls hW.startsW hW.stIdle hinj hW.keepIdle hW.keepArr hS hok hok1
        (by omega) hw
        (fun t ht ↦ (thr_bnd hX hTA h0 ht).2) hs
      exact ⟨h1, fun i h1' hi hIS ↦ h2 i h1' hi fun he ↦ hIS ⟨he.symm, he ▸ hs⟩⟩
  · obtain ⟨h1, h2⟩ := aft_flush hX.laws hX.cls hW.startsW hS hok htbs hf
    exact ⟨h1, fun i h1' hi _ ↦ h2 i h1' hi⟩
  · rw [he]; exact ⟨hS, fun _ _ _ _ _ _ ↦ rfl⟩

/-- **`AftSt` from the arrival at `out` up to `k`**, while thread 0 keeps `Disc`. -/
theorem aft_run {n k : Nat} (hD : Disc lib Call Spawn r L n k)
    (hinj : ∀ a b, a < P.T → b < P.T → L.tb a = L.tb b → a = b) (hT0 : 0 < P.T) (hS : AftSt lib Call Spawn L C P St (r.s n)) :
    ∀ m, n ≤ m → m ≤ k → AftSt lib Call Spawn L C P St (r.s m) := by
  intro m hnm hmk
  induction m with
  | zero => rw [show n = 0 by omega] at hS; exact hS
  | succ m ih =>
    by_cases he : n = m + 1
    · rw [← he]; exact hS
    · exact (aft_move hX hW hTA hSO h0 hD hinj hT0 (by omega) (by omega) (ih (by omega) (by omega))).1

/-- **A worker's view of its private bytes stays** over a window after the arrival at `out` in which it does not
step. -/
theorem aft_frame {n k : Nat} (hD : Disc lib Call Spawn r L n k)
    (hinj : ∀ a b, a < P.T → b < P.T → L.tb a = L.tb b → a = b) (hT0 : 0 < P.T) (hS : AftSt lib Call Spawn L C P St (r.s n))
    {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) {j : Nat} (hj : n ≤ j) :
    ∀ d, j + d ≤ k → (∀ m, j ≤ m → m < j + d → ¬ IS r i m) →
      Gen.Agree x64Rd (C.pv (L.tb i)) ((r.s (j + d)).view A i) ((r.s j).view A i)
  | 0, _, _ => fun _ _ ↦ rfl
  | d + 1, hk, hw => fun x hx ↦ by
    have ih := aft_frame hD hinj hT0 hS h1 hi hj d (by omega) (fun m h1 h2 ↦ hw m h1 (by omega)) x hx
    have hm := (aft_move hX hW hTA hSO h0 hD hinj hT0 (by omega) (by omega)
      (aft_run hX hW hTA hSO h0 hD hinj hT0 hS (j + d) (by omega) (by omega))).2 i h1 hi
      (hw (j + d) (by omega) (by omega)) x hx
    rw [show j + (d + 1) = j + d + 1 by omega]
    exact hm.trans ih

/-- **A worker's view of its private bytes stays from `j` to `k`** when it does not step in between, `j` before the
arrival at `out` (the invariant's frame, `fr_window`) or after it (`aft_frame`). -/
theorem pv_window {n k : Nat} (hn : NotOut lib Call Spawn r out 0 n) (hnk : n ≤ k)
    (hD : Disc lib Call Spawn r L n k) (hinj : ∀ a b, a < P.T → b < P.T → L.tb a = L.tb b → a = b) (hT0 : 0 < P.T)
    (hS : AftSt lib Call Spawn L C P St (r.s n)) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) {j : Nat} (hjk : j ≤ k)
    (hw : ∀ m, j ≤ m → m < k → ¬ IS r i m) :
    Gen.Agree x64Rd (C.pv (L.tb i)) ((r.s k).view A i) ((r.s j).view A i) := by
  by_cases hjn : n ≤ j
  · have := aft_frame hX hW hTA hSO h0 hD hinj hT0 hS h1 hi hjn (k - j) (by omega)
      (fun m h1' h2 ↦ hw m h1' (by omega))
    rwa [show j + (k - j) = k by omega] at this
  · have hiv := win_invL hX hW h0 hn
    obtain ⟨Hb, fl, ls, ms, ps, jc, hIj⟩ := (hiv j (by omega)).1
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hV⟩ :=
      fr_window hX.laws hX.ok hX.cls hW.claims hX.held hW.starts hi hIj (n - j)
      (fun m h1' h2 ↦ hw m h1' (by omega)) (fun m _ h2 ↦ (hiv m (by omega)).2)
      (fun m _ h2 t ht ho ↦ hn m (Nat.zero_le _) (by omega) t ht (hX.out _ ho))
    rw [show j + (n - j) = n by omega] at hV
    have hA := aft_frame hX hW hTA hSO h0 hD hinj hT0 hS h1 hi le_rfl (k - n) (by omega)
      (fun m h1' h2 ↦ hw m (by omega) (by omega))
    rw [show n + (k - n) = k by omega] at hA
    have htb : Gen.tbOf (r.s j) i = L.tb i := by
      obtain ⟨t, ht⟩ := Gen.thr_some (s := ms i) (by rw [hIj.1 i]; simp [hi])
      rw [Gen.tbOf_some ht, (thr_bnd hX hTA h0 ht).2]
    exact fun x hx ↦ (hA x hx).trans (hV x (.inl (by rw [htb]; exact hx)))

/-- **A worker's step after the arrival at `out` is atomic**: it reads in several pieces only its private bytes,
which its view keeps over the window (`pv_window`); what its library call writes are private bytes too, which no
worker reads (`AtomFacts.others`) and thread 0 does not (`Disc`'s `ReadsOffAt`). -/
theorem after_atomic {n k : Nat} (hn : NotOut lib Call Spawn r out 0 n)
    (hat : ∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) (hnk : n ≤ k) (hD : Disc lib Call Spawn r L n k) {i : Nat}
    (hi0 : i ≠ 0) : AtomicAt lib Call Spawn r i k := by
  obtain ⟨hS, hinj, hT0⟩ := aft_start hX hW hTA h0 hn hat
  have hiv := win_inv hX hW h0 hn
  intro t hwk hsk ht hone j hj hwin
  obtain ⟨hiT, htb⟩ := thr_bnd hX hTA h0 ht
  have h1 : 1 ≤ i := by omega
  obtain ⟨p, hp, hfree⟩ | ⟨H, hH⟩ := pool_ph (aft_run hX hW hTA hSO h0 hD hinj hT0 hS k hnk le_rfl).pool h1 hiT ht
  swap
  · exact hW.stAtom r h0 i k H hH t hwk hsk ht hone j hj hwin
  have hV := pv_window hX hW hTA hSO h0 hn hnk hD hinj hT0 hS h1 hiT hj hwin
  refine ⟨fun q hq ↦ ?_, fun hlib q hwq j' h1' h2' t' ht' hst' hrd ↦ ?_⟩
  · exact (hV q (htb ▸ hW.atom.reads _ _ _ _ q _ hp hone hq)).symm
  · have hpv : C.pv (L.tb i) q := htb ▸ hW.atom.wr _ _ _ _ q _ hp hlib hwq
    have hw' : r.who j' ≠ i := fun h ↦ hwin j' h1' h2' ⟨h, h ▸ hst'⟩
    obtain ⟨hwT, htb'⟩ := thr_bnd hX hTA h0 ht'
    have hne : L.tb i ≠ t'.tb := fun h ↦ hw' (hinj _ _ hwT hiT (htb' ▸ h).symm)
    -- a reader at a phase reads no other thread's private byte
    have hph : ∀ p', C.ph t'.st = some p' → False := fun p' hp' ↦
      (hW.atom.others _ _ _ _ q p' hp' hrd).1 (L.tb i) hne hpv
    have hstR : ∀ H, St (r.who j') H (r.s j') → False := fun H hH ↦
      (hW.stReads _ H _ t' _ q hH ht' hrd).1 (L.tb i) hne hpv
    by_cases hjn : j' < n
    · -- before `out` the reader is at a phase, in its claim or in its start
      obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, hphs, hms, hbody, -, -, -, hsts⟩ := hiv j' (by omega)
      rcases Gen.thr_cases hthr hphs hms hbody hwT ht' with ⟨c, -, -, hprog⟩ | hs' | ⟨-, hp', -⟩
      · by_cases htk : C.ph t'.st = some .take
        · exact hph _ htk
        · exact (hW.atom.cothers c _ _ _ _ _ _ _ q hprog htk hrd).1 (L.tb i) hne hpv
      · exact hstR _ (hsts _ hwT hs').1
      · exact hph _ hp'
    · by_cases h0' : r.who j' = 0
      · have hIS : IS r 0 j' := ⟨h0', h0' ▸ hst'⟩
        have ht0 : (r.s j').thr 0 = some t' := h0' ▸ ht'
        have hrd0 := hrd
        rw [h0'] at hrd0
        have hpvL : x64Pv L (L.tb i) q := by rw [← hX.pv]; exact hpv
        exact ((hD.2.2.2 j' (by omega) (by omega) hIS).2.1 t' ht0 q hrd0).1
          (pv_worker (fun a b ha hb ↦ hinj a b (by rw [hX.T]; exact ha) (by rw [hX.T]; exact hb)) h1
            (by rw [← hX.T]; exact hiT) hpvL).1
      · rcases pool_ph (aft_run hX hW hTA hSO h0 hD hinj hT0 hS j' (by omega) (by omega)).pool
          (by omega) hwT ht' with ⟨p', hp', -⟩ | ⟨H, hH⟩
        · exact hph p' hp'
        · exact hstR H hH

/-- **A worker's step after the arrival at `out` is off the library**: the library in order and owning no byte of
`IdleW L` (`WinInst.freeOff`). -/
theorem after_libOff {n k : Nat} (hn : NotOut lib Call Spawn r out 0 n)
    (hat : ∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) (hnk : n ≤ k) (hD : Disc lib Call Spawn r L n k) {i : Nat}
    (hi0 : i ≠ 0) : LibOffAt lib Call Spawn r i k := by
  obtain ⟨hS, hinj, hT0⟩ := aft_start hX hW hTA h0 hn hat
  intro t hw hs ht hnl
  have hSk := aft_run hX hW hTA hSO h0 hD hinj hT0 hS k hnk le_rfl
  have hiT := (thr_bnd hX hTA h0 ht).1
  obtain ⟨p, hp, hf⟩ | ⟨H, hH⟩ := pool_ph hSk.pool (by omega) hiT ht
  · obtain ⟨-, -, -, -, hpw⟩ := hSk.pool
    exact hW.freeOff _ _ _ _ _ (ok_along hSO r (by rw [h0]; exact (hW.lgIdle _ hW.lg0).1) k) hSk.idle hSk.arr hp hf
      (hpw.sm i (by omega) hiT t ht) (hpw.ro_view hX.laws hiT hf) hnl
  · exact hW.stOff r h0 i k H hH t hw hs ht hnl

omit hTA hSO in
/-- **The idle facts before `out`** (`WinConcl.idle`): at each moment before thread 0's first arrival at `out`, by
`IdleInst.pre` along the invariant's states. -/
theorem win_idle {Id : DataMem → Prop} (hId : IdleInst lib Call Spawn L C P St S0 Prog PostC Lg Id) :
    ∀ k, NotOut lib Call Spawn r out 0 k → Id ((r.s k).view A 0) := by
  intro k hn
  induction k with
  | zero => rw [h0]; exact hId.idle0
  | succ k ih =>
    have hn' : NotOut lib Call Spawn r out 0 k := fun m h1 h2 ↦ hn m h1 (by omega)
    have hiv := win_invL hX hW h0 hn k (by omega)
    rcases r.next k with hs | hf | ⟨-, -, he⟩
    · refine hId.pre _ _ _ hiv.1 hiv.2 (.inr ⟨hs, fun t ht ho ↦ ?_⟩) (ih hn')
      by_cases hw0 : r.who k = 0
      · rw [hw0] at ht; exact hn k (Nat.zero_le _) (by omega) t ht (hX.out _ ho)
      · exact Gen.inv_no_out hW.claims hW.starts hiv.1 hw0 ht ho
    · exact hId.pre _ _ _ hiv.1 hiv.2 (.inl hf) (ih hn')
    · rw [he]; exact ih hn'

/-- **The idle facts after `out`**, while thread 0 keeps `Disc`: by `IdleInst.aft` along `AftSt`, thread 0's steps
keeping its view of `IdleW L` (`Disc`'s `Quiet`). -/
theorem win_idleAft {Id : DataMem → Prop} (hId : IdleInst lib Call Spawn L C P St S0 Prog PostC Lg Id) {n k : Nat}
    (hn : NotOut lib Call Spawn r out 0 n) (hat : ∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out)
    (hnk : n ≤ k) (hD : Disc lib Call Spawn r L n k) : Id ((r.s k).view A 0) := by
  obtain ⟨hS, hinj, hT0⟩ := aft_start hX hW hTA h0 hn hat
  suffices h : ∀ m, n ≤ m → m ≤ k → Id ((r.s m).view A 0) from h k hnk le_rfl
  intro m hnm hmk
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            exact win_idle hX hW h0 hId 0 hn
  | succ m ih =>
    by_cases he : n = m + 1
    · subst he; exact win_idle hX hW h0 hId _ hn
    have hSm := aft_run hX hW hTA hSO h0 hD hinj hT0 hS m (by omega) (by omega)
    have hq : r.who m = 0 → Step A (r.who m) (r.s m) (r.s (m + 1)) →
        Keeps (fun q ↦ IdleW L q ∧ ¬ Call.own (r.s (m + 1)).lib q) ((r.s m).view A 0) ((r.s (m + 1)).view A 0) :=
      fun hw hs ↦ (hD.1 m (by omega) (by omega) ⟨hw, hw ▸ hs⟩).1
    have ih' := ih (by omega) (by omega)
    rcases r.next m with hs | hf | ⟨-, -, he⟩
    · exact hId.aft _ _ _ hSm (.inr hs) hq ih'
    · exact hId.aft _ _ _ hSm (.inl hf) hq ih'
    · rw [he]; exact ih'

/-- **WINDOW's `after`** (`WinConcl.after`): from thread 0's first arrival at `out`, while it keeps `Disc`, the
other threads' moves are atomic and off the library, each worker steps as a free worker does, they keep off thread
0's bytes, and the pool stays legal. -/
theorem win_after (H : List (BitVec 64 × Nat)) : ∀ n, NotOut lib Call Spawn r out 0 n →
    (∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) →
    ∀ k, n ≤ k → Disc lib Call Spawn r L n k → (∀ j, n ≤ j → j ≤ k → ¬ Opens L (r.s j)) →
    NoStopTo lib Call Spawn r (k + 1) →
    (∀ i, i ≠ 0 → AtomicAt lib Call Spawn r i k ∧ LibOffAt lib Call Spawn r i k) ∧
      (∀ i t, 1 ≤ i → i < L.T → (r.s k).thr i = some t → t.mode = .run → (r.s k).buf i = [] →
        (∃ S', Step (arch lib Call Spawn) i (r.s k) S') ∨ EndStop lib t.st ∨ PanicStop lib t.st) ∧
      KeepMine lib Call Spawn L H r n k ∧ Gen.PoolOk A x64Rd C P St (r.s k) := by
  intro n hn hat k hnk hD _ _
  obtain ⟨hS, hinj, hT0⟩ := aft_start hX hW hTA h0 hn hat
  have hSk := aft_run hX hW hTA hSO h0 hD hinj hT0 hS k hnk le_rfl
  have hownM : ∀ tb x, C.own tb x → ¬ X64.Mine L (Held lib Call Spawn r H n (k - n)) x := fun tb x h ↦
    x64Own_mine (by rw [hX.own] at h; exact h)
  refine ⟨fun i hi0 ↦ ⟨after_atomic hX hW hTA hSO h0 hn hat hnk hD hi0,
      after_libOff hX hW hTA hSO h0 hn hat hnk hD hi0⟩, fun i t h1 hi ht hr hb ↦ ?_,
    ⟨fun j hj e he x hx hM ↦ ?_, fun _ hst ↦ ?_⟩, hSk.pool⟩
  · exact Gen.pool_safe (Stp := fun l ↦ EndStop lib l ∨ PanicStop lib l)
      (fun S i t p hpo h1 hi ht hr hb hp hf ↦ hX.freeSafe St S i t p hpo h1 hi ht hr hb hp hf) (hW.stSafe _) hSk.pool h1
      (by rw [hX.T]; exact hi) ht hr hb
  · by_cases hjT : j < P.T
    · refine Gen.pool_keep hownM (fun i H' h1 hH e he x hn ↦ ?_) hSk.pool (by omega) hjT e he x.1
        ⟨x, hx, rfl⟩ hM
      obtain ⟨y, hy, rfl⟩ := hn
      exact (hW.stMine r h0 _ (.inr ⟨H, n, k - n, rfl⟩) k i H' (by omega) hH).1 e he y hy
    · rw [hSk.bufT j (by omega)] at he; simp at he
  · obtain ⟨t, ht⟩ := Gen.step_thr hst
    obtain ⟨p, hp, hf⟩ | ⟨H', hH⟩ := pool_ph hSk.pool (by omega) (thr_bnd hX hTA h0 ht).1 ht
    swap
    · exact (hW.stMine r h0 _ (.inr ⟨H, n, k - n, rfl⟩) k _ H' ‹_› hH).2 rfl hst
    obtain ⟨-, -, -, -, hpw⟩ := hSk.pool
    exact keep_step hX.laws hX.cls hownM
      (fun x hx hM ↦ hM.2.2.1 (.inr (.inl (by rw [hX.words.2.2.1] at hx; exact hx)))) ht hp
      (hpw.sm _ (by omega) (thr_bnd hX hTA h0 ht).1 t ht) (hpw.ro_view hX.laws (thr_bnd hX hTA h0 ht).1 hf) hf hst

/-- **The others keep off the bytes thread 0 reads between dispatches** (`IdleRo`: the generation, `Pool::entry`,
`ThreadRo`), from its first arrival at `out` while it keeps `Disc`: no worker's buffer names one, and a worker's
step leaves each on its view but where the library owns it after. The generation and the entry word by the pool's
legal state (a free worker names no tracked byte, and cannot join a closed entry word); `ThreadRo` as no free
worker's own byte (`WinInst.ro`). BETWEEN's `keepE` (`KeepOn` of these bytes). -/
theorem win_keepRo : ∀ n, NotOut lib Call Spawn r out 0 n → (∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) →
    ∀ k, n ≤ k → Disc lib Call Spawn r L n k →
    (∀ j, j ≠ 0 → ∀ e ∈ ((r.s k).buf j).flatten, ∀ x ∈ e.bytes, ¬ IdleRo L x.1) ∧
      (r.who k ≠ 0 → Step (arch lib Call Spawn) (r.who k) (r.s k) (r.s (k + 1)) →
        ∀ q, IdleRo L q → ¬ Call.own (r.s (k + 1)).lib q →
          ((r.s (k + 1)).view A (r.who k)).get? q = ((r.s k).view A (r.who k)).get? q) := by
  intro n hn hat k hnk hD
  obtain ⟨hS, hinj, hT0⟩ := aft_start hX hW hTA h0 hn hat
  have hSk := aft_run hX hW hTA hSO h0 hD hinj hT0 hS k hnk le_rfl
  obtain ⟨ps, ls, hth, hlg, hpw⟩ := hSk.pool
  have hgT : ∀ x, InRange L.p 8 x → P.Trk x := fun x hx ↦ Gen.Site.trk_gen (by rw [hX.words.1]; exact hx)
  have heT : ∀ x, InRange (L.p + BitVec.ofNat 64 poolEntry) 8 x → P.Trk x := fun x hx ↦
    Gen.Site.trk_ent (by rw [hX.words.2.2.1]; exact hx)
  refine ⟨fun j hj e he x hx hR ↦ ?_, fun _ hst q hR ho ↦ ?_⟩
  · by_cases hjT : j < P.T
    · rcases hR with hR | hR | hR
      · exact hlg.off j (by omega) hjT e he x.1 ⟨x, hx, rfl⟩ (hgT _ hR)
      · exact hlg.off j (by omega) hjT e he x.1 ⟨x, hx, rfl⟩ (heT _ hR)
      · by_cases hps : ps j = .start
        · obtain ⟨H, hH⟩ := (hth j (by omega) hjT).2.2 hps
          exact (hW.stMine r h0 (IdleRo L) (.inl rfl) k j H hj hH).1 e he x hx (.inr (.inr hR))
        obtain ⟨t, -, hown⟩ := hlg.own j (by omega) hjT
        exact hW.ro.1 t.tb x.1 (hown hps e he x.1 ⟨x, hx, rfl⟩) hR
    · rw [hSk.bufT j (by omega)] at he; simp at he
  · obtain ⟨t, ht⟩ := Gen.step_thr hst
    obtain ⟨p, hp, hf⟩ | ⟨H, hH⟩ := pool_ph ⟨ps, ls, hth, hlg, hpw⟩ (by omega) (thr_bnd hX hTA h0 ht).1 ht
    swap
    · exact (hW.stMine r h0 (IdleRo L) (.inl rfl) k _ H ‹_› hH).2 rfl hst |>.1 q hR ho
    have hsm := hpw.sm _ (by omega) (thr_bnd hX hTA h0 ht).1 t ht
    have hro := hpw.ro_view hX.laws (thr_bnd hX hTA h0 ht).1 hf
    -- the generation and the entry word: a free worker's move leaves the tracked bytes
    have htrk : P.Trk q → ((r.s (k + 1)).view A (r.who k)).get? q = ((r.s k).view A (r.who k)).get? q :=
      fun hq ↦ worker_view hX.laws hX.cls ht hp hsm hro hst (fun g m l es hsm' hro' hmv hdir _ ↦
        free_trk hX.laws (hX.cls.ev _ _ _ _ _ _ _ _ hp hsm' hro' hmv) hf
          (fun hd ↦ by rw [hdir hd]; exact hlg.closed) hq) ho
    rcases hR with hR | hR | hR
    · exact htrk (hgT _ hR)
    · exact htrk (heT _ hR)
    · exact (keep_step hX.laws hX.cls (M := ThreadRo) hW.ro.1 (fun x hx hr ↦ hW.ro.2 x hr hx) ht hp hsm hro hf
        hst).1 q hR ho

/-- **WINDOW's conclusion from the invariant**: for a site whose data reads the threads by `C` and the site by `P`,
with the x86 instance's facts (`X64Inst`, `WinInst`), `DrainEnds`' `ThreadsAt` and `SpawnOk`, every run from `S0`
meets `WinConcl`. `ThreadsPassNoExit` (`hpass`) is OWED: the window's steps by phase and the claims' traces give it
when they are proved. -/
theorem window_of {d : SiteData (G := G)} {H : List (BitVec 64 × Nat)} {B : Int64 → Prop} (hd : d.cls = C)
    (hs : d.site = P) (hst : d.st = St) (hT : 0 < P.T)
    (hId : IdleInst lib Call Spawn L C P St S0 Prog PostC Lg (IdleAt L d.σ d.tbs d.off d.lines))
    (hpass : ∀ k i t, NotOut lib Call Spawn r out 0 k → (r.s k).thr i = some t → ¬ B t.st.pc) :
    WinConcl lib Call Spawn rt L S0 out I Post H As d B r := by
  subst hd hs hst
  exact { safe := fun _ hS _ _ ht hr hb ↦ win_safe hX hW hS ht hr hb
          upto := fun i j hn _ ↦ win_upto hX hW h0 i j hn
          atOut := fun _ _ hn _ ht hpc ↦ win_atOut hX hW h0 hn ht hpc
          avoid := fun _ _ hn ht ↦ win_avoid hX hW h0 hn ht
          idle := win_idle hX hW h0 hId
          after := fun n hn hat k hnk hD ho hns ↦
            let h := win_after hX hW hTA hSO h0 H n hn hat k hnk hD ho hns
            ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, win_idleAft hX hW hTA hSO h0 hId hn hat hnk hD⟩
          live := fun hf ↦ win_live hX hW h0 hT hf
          passNoExit := hpass }

end

end

end ProverAsm.Threads.Inv
