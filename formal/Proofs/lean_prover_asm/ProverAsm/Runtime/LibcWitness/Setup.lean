module

public import ProverAsm.Runtime.LibcWitness.HostImage

/-!
# The two setups on the witness host

`topologyInit_spec`: `TOPOLOGY`'s setup writes two performance workers and no efficiency worker, and returns.

`pool2_run`: `POOL`'s setup, when `TOPOLOGY` says two workers, `0` of them efficiency workers, the heap has 1056 bytes and the next block is at a multiple of 128, RETURNS with its
post: it takes four blocks from the runtime: the `Pool`, the two workers' array, the late worker's record and its block of thread-local
storage. The first three are live; no live block holds the last, and the runtime keeps 8 bytes of it, the worker's `CURRENT`, whose value
its invariant states. So the late
worker's memory is as `WorkersFresh`, `PoolLive` and `StartApart` say, and `ThreadId`'s `COUNTER` has gone up by one.

`poolInit_spec`: `POOL`'s setup (which stops in every other case) meets its contract, for the `SCRATCH` at `@DTPOFF` `0`, where the code puts the late worker's.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- std's statics are at `0x9300` to `0x931C` and in the dispatcher's block of thread-local storage: their values survive a change elsewhere. -/
theorem stdUsable_frame {tb : BitVec 64} {d d' : DataMem} (ht : tb = BitVec.ofNat 64 tlsBase) (h : StdUsable tb d)
    (he : ∀ p : BitVec 64, (0x9300 ≤ p.toNat ∧ p.toNat < 0x931C) ∨ (0x300000C8 ≤ p.toNat ∧ p.toNat < 0x300000D8) → d'.get? p = d.get? p) :
    StdUsable tb d' := by
  subst ht
  have f : ∀ (A : Nat) {n v : Nat}, (0x9300 ≤ A ∧ A + n ≤ 0x931C) ∨ (0x300000C8 ≤ A ∧ A + n ≤ 0x300000D8) →
      WordAt d (BitVec.ofNat 64 A) n v → WordAt d' (BitVec.ofNat 64 A) n v := fun A n v h1 hw => hw.of_agree fun i hi => he _ (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)
  unfold StdUsable spawnHooksCell at h ⊢
  rw [host_envLock, host_dlsym, host_spawnHooks, host_spawnMin,
    show BitVec.ofNat 64 tlsBase + 0xC8#64 = BitVec.ofNat 64 0x300000C8 by decide,
    show BitVec.ofNat 64 0x300000C8 + 8#64 = BitVec.ofNat 64 0x300000D0 by decide] at h ⊢
  obtain ⟨h1, h2, h3, ⟨b, hb, h4⟩, h5⟩ := h
  exact ⟨f 0x9310 (by decide) h1, h2.imp (f 0x9308 (by decide)) (Or.imp (f 0x9308 (by decide)) (f 0x9308 (by decide))),
    f 0x300000C8 (by decide) h3, ⟨b, hb, f 0x300000D0 (by decide) h4⟩, h5.imp (f 0x9300 (by decide)) (f 0x9300 (by decide))⟩

/-- `getrandom`'s statics, at `0x9330` to `0x933A`, keep their values through a change elsewhere. -/
theorem randomStatics_frame {d d' : DataMem} (h : RandomStatics d)
    (he : ∀ p : BitVec 64, 0x9330 ≤ p.toNat ∧ p.toNat < 0x933A → d'.get? p = d.get? p) : RandomStatics d' := by
  have f : ∀ (A : Nat) {n v : Nat}, 0x9330 ≤ A ∧ A + n ≤ 0x933A →
      WordAt d (BitVec.ofNat 64 A) n v → WordAt d' (BitVec.ofNat 64 A) n v := fun A n v h1 hw => hw.of_agree fun i hi => he _ (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)
  have e5 : (Kraken.label! hrkDevice).toBitVec = BitVec.ofNat 64 0x9330 := host_device
  have e6 : (Kraken.label! hrkAvail).toBitVec = BitVec.ofNat 64 0x9338 := host_sec 19 (by decide +kernel)
  have e7 : (Kraken.label! hrkInsecure).toBitVec = BitVec.ofNat 64 0x9339 := host_sec 20 (by decide +kernel)
  unfold RandomStatics at h ⊢
  rw [e5, e6, e7] at h ⊢
  obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := h
  exact ⟨⟨a, ha, f 0x9338 (by decide) h1⟩, ⟨b, hb, f 0x9339 (by decide) h2⟩, h3.imp (f 0x9330 (by decide)) (f 0x9330 (by decide))⟩

section
variable {k B S : Nat}

/-- **`TOPOLOGY`'s setup meets its contract**, for the witness's runtime, with `TOPOLOGY` at
`topoW`: it writes two performance workers. -/
theorem topologyInit_spec (hp : NativeRustcX64.Placed libc k) : TopologyInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase) := by
  have htopo := host_topo
  rintro σ m ⟨hpre, -, hmap, -, hstk, hga, -, -, -, hstd, -, hrnd, -⟩
  replace hstk := fun p hp => (hstk p hp).1
  rw [htopo] at hmap hstk hga
  rw [show Kraken.label! topologyInitLabel = Host.addrOf (k + off 20) from lbl hp rfl]
  obtain ⟨h, hi⟩ := hpre.2.1
  let env := Env.ofMachine m [(topoW, 24)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, by unfold NoWrap; decide⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sTopo m := match_ofMachine ⟨rfl, trivial⟩ trivial
    ⟨by simp only [Env.base_ofMachine_eq]; exact htopo.symm, trivial⟩ trivial trivial
  refine exec_then (blk hp rfl (by simp [topo])) e_topo hwf (fun _ h => nomatch h) hm
    fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  rw [nxt (i := 20) rfl] at hpc1
  have w1 : WordAt st1.data.dmem topoW 8 2 := by
    have := wordAt_of_write hm1 (r := 0) (o := 0) (n := 8) (v := .lit 2) rfl (by decide)
      (by find_write) (x := 2) (by simp [Sym.eval])
    simpa using this
  have w2 : WordAt st1.data.dmem (topoW + 8#64) 8 0 :=
    wordAt_of_write hm1 (r := 0) (o := 8) (n := 8) (v := .lit 0) rfl (by decide) (by find_write) (by simp [Sym.eval])
  have w3 : WordAt st1.data.dmem (topoW + 16#64) 4 0 :=
    wordAt_of_write hm1 (r := 0) (o := 16) (n := 4) (v := .lit 0) rfl (by decide) (by find_write) (by simp [Sym.eval])
  have hout : ∀ p, ¬ InRange topoW 24 p → st1.data.dmem.get? p = m.dmem.get? p := by
    intro p hp'
    rw [hm1.get?_mem0 hwf, Env.ofMachine_mem0]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> cases hb <;>
      exact hp' ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)
  have hoff : ∀ p : BitVec 64, 0x8018 ≤ p.toNat → ¬ InRange topoW 24 p := fun p hq hr => by
    rw [inRange_iff (by decide)] at hr
    simp only [BitVec.toNat_ofNat] at hr
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hslot : ∀ i < 8, st1.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi' =>
    hout _ fun hr => hstk _ hr (slot_scratchRet hpre.1 hi')
  refine Eventually.mono (ret1 hp (i := 21) rfl (by simp [topor]) e_topor rfl rfl rfl (by decide)
    hpc1 (stackOk_zero hpre.1) (Match.reg_eq hm hm1 rfl rfl) hslot)
    fun st2 ⟨h1, h2, h3, _, h5⟩ => .inl ⟨h1, h2, σ, 2, ?_, fun _ h => .inl h, fun _ h => h, ?_, by decide,
      fun p _ hu => by rw [h3, hout p (not_inRange_of_unm hmap hu)]; exact hu, fun _ hb hn => absurd hb hn,
      stdUsable_frame hi.tls0 hstd fun p hq => by rw [h3]; exact hout p (hoff p (by omega)),
      randomStatics_frame hrnd.1 fun p hq => by rw [h3]; exact hout p (hoff p (by omega))⟩
  · refine ⟨((Match.saved hm hm1 hwf rfl (by decide)).trans h5),
      ⟨h, hi.ofKept fun p hp' => by
        rw [h3, hout p (not_inRange_heap (by decide) hp')]⟩,
      LiveApart.kept hpre.2.2.1 fun p hp' => by rw [h3]; exact hk1 p hp', fun p hp' => ?_,
      fun _ h => .inl h, GotSlots.frame hpre.2.2.2.2.1 fun l hl i hi' => by
        rw [h3]; exact hout _ (hga l hl i hi'), rfl, rfl⟩
    rw [h3]
    exact hout p fun hr => hp' (.inr (.inr (.inl (.inl (by rw [htopo]; exact hr)))))
  · unfold TopologyAt
    rw [htopo]
    refine ⟨2, 0, ?_, ?_, ?_, rfl, by decide⟩ <;> rw [h3]
    · exact w1
    · exact w2
    · exact w3


/-! ## One block more -/

/-- `HeapInv` without the bump word and the threads: what each allocation keeps while the bump word is not written yet. -/
structure HeapCore (σ : RtState) (d : DataMem) (h : Nat) : Prop where
  lo : heapStart ≤ h
  hi : h ≤ heapEnd
  al : h % 16 = 0
  ownBump : ∀ i < 16, σ.own (bumpW + BitVec.ofNat 64 i)
  free : ∀ p : BitVec 64, h ≤ p.toNat → p.toNat < heapEnd → σ.own p ∧ (d.get? p).isSome
  live : ∀ b ∈ σ.live, heapStart + 16 ≤ b.1.toNat ∧ b.1.toNat ≤ h ∧
    WordAt d (b.1 - 8#64) 8 b.2 ∧ ∀ i < 8, σ.own (b.1 - 8#64 + BitVec.ofNat 64 i)
  owns : ∃ hs, Walk d h heapStart hs ∧
    ∀ p, σ.own p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr hs p

/-- The 8 bytes below an address above 8. -/
theorem below8 (x : BitVec 64) {i : Nat} (hi : i < 8) (hx : 8 ≤ x.toNat) :
    (x - 8#64 + BitVec.ofNat 64 i).toNat = x.toNat - 8 + i := by
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The heap after an allocation** of `n` bytes at `h`, its header written. -/
theorem HeapCore.step {σ : RtState} {d : DataMem} {h n : Nat} (c : HeapCore σ d h)
    (hw : WordAt d (BitVec.ofNat 64 h + BitVec.ofNat 64 8) 8 n) (hn : bumpNext h n ≤ heapEnd) :
    HeapCore (grant σ (BitVec.ofNat 64 (h + 16)) n) d (bumpNext h n) := by
  obtain ⟨hs, w, ho⟩ := c.owns
  have hlt := lt_bumpNext h n
  have hE : heapEnd = 0x20000000 := rfl
  have hS : heapStart = 0x10000010 := rfl
  have hlo := c.lo
  rw [← BitVec.ofNat_add] at hw
  have hog := own_grant c.lo c.al hn w.bounds ho
  have hq : (BitVec.ofNat 64 (h + 16)).toNat = h + 16 := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨by omega, hn, by unfold bumpNext; omega, fun i hi => (hog _).2 (.inl (inRange_ofNat hi (by decide))),
    fun p h1 h2 => ⟨(hog p).2 (.inr (.inl ⟨h1, h2⟩)), (c.free p (by omega) h2).2⟩, fun b hb => ?_,
    ⟨_, w.snoc (fun _ _ => rfl) hw, hog⟩⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · have e : BitVec.ofNat 64 (h + 16) - 8#64 = BitVec.ofNat 64 (h + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hq]
      simp only [BitVec.toNat_ofNat]
      omega
    refine ⟨by rw [hq]; omega, by rw [hq]; omega, by rw [e]; exact hw, fun i hi => ?_⟩
    rw [e]
    exact (hog _).2 (.inr (.inr ⟨h + 8, by simp, inRange_ofNat hi (by decide)⟩))
  · obtain ⟨a1, a2, a3, a4⟩ := c.live b hb
    refine ⟨a1, by omega, a3, fun i hi => ?_⟩
    have e := below8 b.1 hi (by omega)
    rcases (ho _).1 (a4 i hi) with hr | hr | ⟨a, ha, hr⟩
    · exact (hog _).2 (.inl hr)
    · rw [e] at hr; omega
    · exact (hog _).2 (.inr (.inr ⟨a, by simp [ha], hr⟩))

/-- A live block ends below `h`. -/
theorem HeapCore.below {σ : RtState} {d : DataMem} {h : Nat} (c : HeapCore σ d h) (hla : LiveApart σ d) (hh : h < heapEnd) :
    ∀ b ∈ σ.live, b.1.toNat + b.2 ≤ h := fun b hb => by
  obtain ⟨-, a2, -, -⟩ := c.live b hb
  have hE : heapEnd = 0x20000000 := rfl
  have hnw := (hla.2.2 b hb).2.1
  unfold NoWrap at hnw
  refine Classical.byContradiction fun hc => hla.1 b hb (h - b.1.toNat) (by omega) ?_
  have e : (b.1 + BitVec.ofNat 64 (h - b.1.toNat)).toNat = h := by
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  exact (c.free _ (by rw [e]) (by rw [e]; exact hh)).1

/-- **The live blocks after an allocation** are apart, mapped and none of the runtime's. -/
theorem LiveApart.step {σ : RtState} {d : DataMem} {h n : Nat} (hla : LiveApart σ d) (c : HeapCore σ d h)
    (hn : bumpNext h n ≤ heapEnd) (h0 : 0 < n) : LiveApart (grant σ (BitVec.ofNat 64 (h + 16)) n) d := by
  have hlt := lt_bumpNext h n
  have hE : heapEnd = 0x20000000 := rfl
  have hlo : 0x10000010 ≤ h := c.lo
  have hbn : h + 16 + n ≤ bumpNext h n := by unfold bumpNext; omega
  have hq : (BitVec.ofNat 64 (h + 16)).toNat = h + 16 := by rw [BitVec.toNat_ofNat]; omega
  have hbl := c.below hla (by omega)
  refine ⟨fun b hb i hi ho => ?_, List.pairwise_cons.mpr ⟨fun b hb => .inr ?_, hla.2.1⟩, fun b hb => ?_⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ho.2.1 (inRange_ofNat hi (by omega))
    · exact hla.1 b hb i hi ho.1
  · have := hbl b hb
    show b.1.toNat + b.2 ≤ (BitVec.ofNat 64 (h + 16)).toNat
    omega
  · rcases List.mem_cons.mp hb with rfl | hb
    · have e : ∀ i < n, (BitVec.ofNat 64 (h + 16) + BitVec.ofNat 64 i).toNat = h + 16 + i := fun i hi => by
        rw [toNat_add_ofNat _ _ (by omega), hq]
      refine ⟨fun i hi => (c.free _ ?_ ?_).2, by unfold NoWrap; dsimp only; omega, fun h => ?_, by dsimp only; omega, h0,
        by dsimp only; omega⟩
      · rw [e i hi]; omega
      · rw [e i hi]; have : i < n := hi; omega
      · have := congrArg BitVec.toNat h
        dsimp only at this
        rw [hq] at this
        simp at this
    · exact hla.2.2 b hb

/-! ## `POOL`'s setup with two threads: its stores -/

/-- The words that `POOL`'s setup leaves, with the bump value `h` before it. -/
structure Stores (h : Nat) (d' : DataMem) : Prop where
  h1 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 8) 8 640
  en : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 272) 8 0xFFFFFFFFFFFFFFFF
  l1 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 552) 5 0
  l2 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 560) 5 0
  pl : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 568) 8 0
  wk : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 592) 8 (BitVec.ofNat 64 h + 672#64).toNat
  wl : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 600) 8 2
  h2 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 664) 8 48
  o0 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 680) 4 1
  o1 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 704) 4 1
  h3 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 728) 8 48
  h4 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 792) 8 256
  s0 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 800) 8 0
  s1 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 808) 8 0
  s2 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 816) 8 64
  s3 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 824) 8 0
  s4 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 832) 1 1
  cu : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 952) 8 (BitVec.ofNat 64 h + 752#64).toNat
  rc : WordAt d' (bumpW + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 h + 736#64).toNat
  bu : WordAt d' (bumpW + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 h + 1056#64).toNat
  po : WordAt d' (poolW + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 h + 16#64).toNat
  on : WordAt d' (poolW + BitVec.ofNat 64 8) 4 0

/-- What the setup's block writes. -/
abbrev outS (h : Nat) (d d' : DataMem) : Prop :=
  ∀ q, ¬ InRange poolW 16 q → ¬ InRange (BitVec.ofNat 64 h) 1056 q → ¬ InRange bumpW 16 q → ¬ InRange ctrW 8 q →
    d'.get? q = d.get? q

abbrev env2 (d : MachineData) (h : Nat) : Env :=
  Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 1056), (bumpW, 16), (ctrW, 8)]

/-- The write that covers each of at most 8 bytes, byte by byte. -/
macro "find_at" : tactic => `(tactic| (
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;> first | rfl | omega))

theorem stores_of {d : MachineData} {h : Nat} {S' : SState} {x : Exit} (hx : exec pl1 sPool2 = some (S', x)) {m : MachineData}
    (hm : Match (env2 d h) S' m) : Stores h m.dmem := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact {
    h1 := wordAt_of_write hm (r := 1) (o := 8) (n := 8) (v := .lit 640) rfl (by decide) (by find_at) (by simp [Sym.eval])
    en := wordAt_of_write hm (r := 1) (o := 272) (n := 8) (v := .lit 0xFFFFFFFFFFFFFFFF) rfl (by decide) (by find_at) (by simp [Sym.eval])
    cu := wordAt_of_write hm (r := 1) (o := 952) (n := 8) (v := .ptr 1 752) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    l1 := wordAt_of_write hm (r := 1) (o := 552) (n := 5) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    l2 := wordAt_of_write hm (r := 1) (o := 560) (n := 5) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    pl := wordAt_of_write hm (r := 1) (o := 568) (n := 8) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    wk := wordAt_of_write hm (r := 1) (o := 592) (n := 8) (v := .ptr 1 672) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    wl := wordAt_of_write hm (r := 1) (o := 600) (n := 8) (v := .lit 2) rfl (by decide) (by find_at) (by simp [Sym.eval])
    h2 := wordAt_of_write hm (r := 1) (o := 664) (n := 8) (v := .lit 48) rfl (by decide) (by find_at) (by simp [Sym.eval])
    o0 := wordAt_of_write hm (r := 1) (o := 680) (n := 4) (v := .lit 1) rfl (by decide) (by find_at) (by simp [Sym.eval])
    o1 := wordAt_of_write hm (r := 1) (o := 704) (n := 4) (v := .lit 1) rfl (by decide) (by find_at) (by simp [Sym.eval])
    h3 := wordAt_of_write hm (r := 1) (o := 728) (n := 8) (v := .lit 48) rfl (by decide) (by find_at) (by simp [Sym.eval])
    h4 := wordAt_of_write hm (r := 1) (o := 792) (n := 8) (v := .lit 256) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s0 := wordAt_of_write hm (r := 1) (o := 800) (n := 8) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s1 := wordAt_of_write hm (r := 1) (o := 808) (n := 8) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s2 := wordAt_of_write hm (r := 1) (o := 816) (n := 8) (v := .lit 64) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s3 := wordAt_of_write hm (r := 1) (o := 824) (n := 8) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s4 := wordAt_of_write hm (r := 1) (o := 832) (n := 1) (v := .lit 1) rfl (by decide) (by find_at) (by simp [Sym.eval])
    rc := wordAt_of_write hm (r := 2) (o := 8) (n := 8) (v := .ptr 1 736) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    bu := wordAt_of_write hm (r := 2) (o := 0) (n := 8) (v := .ptr 1 1056) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    po := wordAt_of_write hm (r := 0) (o := 0) (n := 8) (v := .ptr 1 16) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    on := wordAt_of_write hm (r := 0) (o := 8) (n := 4) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval]) }

/-- `ThreadId`'s `COUNTER` goes up by one. -/
theorem counter_of {d : MachineData} {h : Nat} {S' : SState} {x : Exit} (hx : exec pl1 sPool2 = some (S', x)) {m : MachineData}
    (hm : Match (env2 d h) S' m) {v : Nat} (hv : WordAt d.dmem ctrW 8 v) : WordAt m.dmem ctrW 8 ((v + 1) % 2 ^ 64) := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  have l : (env2 d h).load 3 0 8 = BitVec.ofNat 64 v := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hv)
  have hb := hm.bytesAt_write (r := 3) (o := 0) (n := 8) (b := ctrW) (sz := 8) rfl (by omega) (by find_at)
  rw [BitVec.add_zero] at hb
  refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
  simp [Sym.eval, BinOp.apply, low_W64, ext_W64, l, BitVec.toNat_add, Nat.add_comm 1 v]

theorem outS_of {d : MachineData} {h : Nat} {S' : SState} {x : Exit} (hx : exec pl1 sPool2 = some (S', x)) {m : MachineData}
    (hm : Match (env2 d h) S' m) (hh : h + 1056 < 2 ^ 64) (hwf : (env2 d h).WF) : outS h d.dmem m.dmem := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  intro q h1 h2 h3 h4
  rw [hm.get?_mem0 hwf, Env.ofMachine_mem0]
  rintro ⟨w, hw', b, sz, hb', hb1, hb2⟩
  rw [inRange_iff (by decide)] at h1 h3 h4
  rw [inRange_iff (by rw [hhw]; omega), hhw] at h2
  simp only [BitVec.toNat_ofNat] at h1 h3 h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb' <;>
    dsimp only at hb1 hb2 <;> simp only [BitVec.toNat_ofNat] at hb1 hb2 <;> omega

/-! ## The state after it -/

/-- The runtime after `POOL`'s setup with two threads from the bump value `h`: four allocations; the fourth block, the late worker's
thread-local storage, is not among the live ones, and the runtime keeps the worker's `CURRENT`. -/
def pool2σ (σ : RtState) (h : Nat) : RtState :=
  ⟨fun p => (grant (grant (grant (grant σ (BitVec.ofNat 64 (h + 16)) 640) (BitVec.ofNat 64 (h + 672)) 48) (BitVec.ofNat 64 (h + 736)) 48)
      (BitVec.ofNat 64 (h + 800)) 256).own p ∨ InRange (BitVec.ofNat 64 (h + 952)) 8 p,
    (BitVec.ofNat 64 (h + 736), 48) :: (BitVec.ofNat 64 (h + 672), 48) :: (BitVec.ofNat 64 (h + 16), 640) :: σ.live,
    wtls (h + 736), wthr (h + 736), σ.arg⟩

/-- No worker is there: the word at `thrW` is `0`. -/
theorem HeapInv.noWorker {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) (ht : σ.tls 1 = 0) : WordAt d thrW 8 0 := by
  obtain ⟨v, hw, h1, -, hc⟩ := hi.threads
  by_cases h0 : v = 0
  · exact h0 ▸ hw
  · have hle : h ≤ 0x20000000 := hi.hi
    have hc1 := (hc h0).2.1
    rw [h1, wtls, ite_eq_right (by decide), ite_eq_left ⟨rfl, h0⟩] at ht
    have := congrArg BitVec.toNat ht
    rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega

/-- The heap's state where no worker is there. -/
theorem HeapInv.core {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) (hz : WordAt d thrW 8 0) : HeapCore σ d h := by
  obtain ⟨hs, w, ho⟩ := hi.owns
  rw [thrOf, hz.2, show cells 0 = [] from rfl, List.nil_append] at ho
  exact ⟨hi.lo, hi.hi, hi.al, hi.ownBump, hi.free, hi.live, hs, w, ho⟩

/-- **The heap and the live blocks after the setup.** -/
theorem pool2_inv {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h) (hz : WordAt d thrW 8 0) (hla : LiveApart σ d) (hroom : h ≤ 0x1ffffbe0)
    (hk : Kept d d') (st : Stores h d') (hout : outS h d d') :
    HeapInv (pool2σ σ h) d' (h + 1056) ∧ LiveApart (pool2σ σ h) d' := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hal := hi.al
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have hE : heapEnd = 0x20000000 := rfl
  have hbA : bumpAddr = 0x10000000 := rfl
  -- A byte between the runtime's 16 bytes and `h` is as before.
  have hold : ∀ p : BitVec 64, 0x10000010 ≤ p.toNat → p.toNat < h → d'.get? p = d.get? p := fun p h1 h2 => by
    refine hout p (fun hr => ?_) (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
    · rw [inRange_iff (by decide)] at hr; simp only [BitVec.toNat_ofNat] at hr; omega
    · rw [inRange_iff (by rw [hhw]; omega), hhw] at hr; omega
    · rw [inRange_iff (by decide)] at hr; simp only [BitVec.toNat_ofNat] at hr; omega
    · rw [inRange_iff (by decide)] at hr; simp only [BitVec.toNat_ofNat] at hr; omega
  have hbel := (hi.core hz).below hla (show h < 0x20000000 by omega)
  have c0 : HeapCore σ d' h := by
    obtain ⟨hs, w, ho⟩ := (hi.core hz).owns
    refine ⟨hi.lo, hi.hi, hi.al, hi.ownBump, fun p h1 h2 => ⟨(hi.free p h1 h2).1, hk _ (hi.free p h1 h2).2⟩, fun b hb => ?_,
      hs, w.frame fun p hp => ?_, ho⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb
      have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
      refine ⟨a1, a2, a3.of_agree fun i hi' => ?_, a4⟩
      have e := below8 b.1 hi' (by omega)
      exact hold _ (by omega) (by omega)
    · have := hp.addr w.bounds (by omega)
      have h3 : heapStart = 0x10000010 := rfl
      exact hold p (by omega) (by omega)
  have e1 : bumpNext h 640 = h + 656 := by unfold bumpNext; omega
  have e2 : bumpNext (h + 656) 48 = h + 720 := by unfold bumpNext; omega
  have e3 : bumpNext (h + 720) 48 = h + 784 := by unfold bumpNext; omega
  have e4 : bumpNext (h + 784) 256 = h + 1056 := by unfold bumpNext; omega
  have hd : ∀ {a o n : Nat}, WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 (a + o)) 8 n →
      WordAt d' (BitVec.ofNat 64 (h + a) + BitVec.ofNat 64 o) 8 n := fun {a o n} hw => by
    rwa [← BitVec.ofNat_add, Nat.add_assoc, BitVec.ofNat_add]
  have l0 : LiveApart σ d' := LiveApart.kept hla hk
  have c1 := c0.step st.h1 (by omega)
  have l1 := LiveApart.step l0 c0 (n := 640) (by omega) (by decide)
  rw [e1] at c1
  have c2 := c1.step (hd (a := 656) (o := 8) st.h2) (by omega)
  have l2 := LiveApart.step l1 c1 (n := 48) (by omega) (by decide)
  rw [e2] at c2
  have c3 := c2.step (hd (a := 720) (o := 8) st.h3) (by omega)
  have l3 := LiveApart.step l2 c2 (n := 48) (by omega) (by decide)
  rw [e3] at c3
  have c4 := c3.step (hd (a := 784) (o := 8) st.h4) (by omega)
  have l4 := LiveApart.step l3 c3 (n := 256) (by omega) (by decide)
  rw [e4] at c4
  have hT : ∀ i, h + i < 2 ^ 64 → (BitVec.ofNat 64 h + BitVec.ofNat 64 i).toNat = h + i := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by omega), hhw]
  have hbu := st.bu
  have hrc := st.rc
  rw [show (BitVec.ofNat 64 h + 1056#64).toNat = h + 1056 from hT 1056 (by omega), BitVec.add_zero] at hbu
  rw [show (BitVec.ofNat 64 h + 736#64).toNat = h + 736 from hT 736 (by omega),
    show bumpW + BitVec.ofNat 64 8 = thrW by decide] at hrc
  have hcu : WordAt d' (BitVec.ofNat 64 (h + 736 + 0xD8)) 8 (h + 736 + 16) := by
    have := st.cu
    rw [show (BitVec.ofNat 64 h + 752#64).toNat = h + 752 from hT 752 (by omega), ← BitVec.ofNat_add] at this
    exact this
  have h5 : thrOf d' = h + 736 := hrc.2
  refine ⟨⟨hbu, c4.lo, c4.hi, c4.al, fun i hi' => .inl (c4.ownBump i hi'), fun p h1 h2 => ⟨.inl (c4.free p h1 h2).1, (c4.free p h1 h2).2⟩,
      fun b hb => ?_, ?_, h + 736, hrc, rfl, rfl, fun _ => ⟨by show 0x10000010 + 8 ≤ _; omega, by omega, hcu⟩⟩,
    fun b hb i hi' ho => ho.elim (l4.1 b (List.mem_cons_of_mem _ hb) i hi') fun ho => ?_, (List.pairwise_cons.mp l4.2.1).2,
    fun b hb => l4.2.2 b (List.mem_cons_of_mem _ hb)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := c4.live b (List.mem_cons_of_mem _ hb)
    exact ⟨a1, a2, a3, fun i hi' => .inl (a4 i hi')⟩
  · obtain ⟨hs, w, ho⟩ := c4.owns
    refine ⟨hs, w, fun p => ?_⟩
    rw [h5, cells, ite_eq_right (by omega)]
    refine (or_congr (ho p) Iff.rfl).trans ⟨fun h' => ?_, fun h' => ?_⟩
    · rcases h' with (h' | h' | ⟨a, ha, h'⟩) | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr ⟨a, List.mem_append_right _ ha, h'⟩)
      · exact .inr (.inr ⟨h + 736 + 0xD8, List.mem_append_left _ (List.mem_singleton_self _), h'⟩)
    · rcases h' with h' | h' | ⟨a, ha, h'⟩
      · exact .inl (.inl h')
      · exact .inl (.inr (.inl h'))
      · rcases List.mem_append.mp ha with ha | ha
        · rw [List.mem_singleton] at ha
          subst ha
          exact .inr h'
        · exact .inl (.inr (.inr ⟨a, ha, h'⟩))
  · have hnw := (l4.2.2 b (List.mem_cons_of_mem _ hb)).2.1
    unfold NoWrap at hnw
    have e : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
    have e' : (BitVec.ofNat 64 (h + 952)).toNat = h + 952 := by rw [BitVec.toNat_ofNat]; omega
    rw [inRange_iff (by rw [e']; omega), e, e'] at ho
    simp only [pool2σ, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · simp only [BitVec.toNat_ofNat] at ho hi'; omega
    · simp only [BitVec.toNat_ofNat] at ho hi'; omega
    · simp only [BitVec.toNat_ofNat] at ho hi'; omega
    · have := hbel b hb; omega

/-- A range of the host's memory, by address. -/
theorem rgN {A n : Nat} {q : BitVec 64} (h : InRange (BitVec.ofNat 64 A) n q) (hA : A + n < 2 ^ 64) :
    A ≤ q.toNat ∧ q.toNat < A + n := by
  have e : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  rw [inRange_iff (by rw [e]; omega), e] at h
  exact h

theorem rgN' {A n : Nat} {q : BitVec 64} (h : A ≤ q.toNat ∧ q.toNat < A + n) (hA : A + n < 2 ^ 64) :
    InRange (BitVec.ofNat 64 A) n q := by
  have e : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  rw [inRange_iff (by rw [e]; omega), e]
  exact h

/-- **The post of `POOL`'s setup with two threads**, from its stores: the runtime at `pool2σ σ h`, the pool at `h + 16`, the workers'
array at `h + 672`; and the runtime owns none of the memory that the threads use (`WorkerMem`). -/
theorem pool2_post {σ : RtState} {m m' : MachineData} {h : Nat} (hpre : RtPre (wrt B) S σ m)
    (hi : HeapInv σ m.dmem h) (hroom : h ≤ 0x1ffffbe0) (hnp : NoPanic m.dmem) (hmapP : Mapped m.dmem poolW 16)
    (hmapC : Mapped m.dmem ctrW 8) (hz : WordAt m.dmem thrW 8 0) (h128 : h % 128 = 112) (hstd : StdUsable (σ.tls 0) m.dmem) (hs : Saved m m') (hk : Kept m.dmem m'.dmem) (hout : outS h m.dmem m'.dmem)
    (hnotW : ∀ q, (scratchRet m S q ∨ ∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) →
      m'.dmem.get? q = m.dmem.get? q) (st : Stores h m'.dmem) :
    PoolPost (wrt B) S 0 σ 2 m m' (pool2σ σ h) (BitVec.ofNat 64 (h + 16)) (BitVec.ofNat 64 (h + 672)) ∧
      ∀ q, WorkerMem (pool2σ σ h) (BitVec.ofNat 64 (h + 672)) 2 (pool2σ σ h).tls m'.dmem q → ¬ (pool2σ σ h).own q := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨hI, hL⟩ := pool2_inv hi hz hpre.2.2.1 hroom hk st hout
  have at_ : ∀ {a o n v : Nat}, WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 (a + o)) n v →
      WordAt m'.dmem (BitVec.ofNat 64 (h + a) + BitVec.ofNat 64 o) n v := fun {a o n v} hw => by
    rwa [← BitVec.ofNat_add, Nat.add_assoc, BitVec.ofNat_add]
  have hfree : ∀ q : BitVec 64, h ≤ q.toNat → q.toNat < h + 1056 → σ.own q ∧ (m.dmem.get? q).isSome := fun q h1 h2 =>
    hi.free q h1 (by show _ < 0x20000000; omega)
  -- What the runtime gives up: the pool, the workers' array, the record, and the late worker's block.
  have hgone : ∀ q : BitVec 64, (h + 16 ≤ q.toNat ∧ q.toNat < h + 656) ∨ (h + 672 ≤ q.toNat ∧ q.toNat < h + 720) ∨
      (h + 736 ≤ q.toNat ∧ q.toNat < h + 784) ∨ (h + 800 ≤ q.toNat ∧ q.toNat < h + 952) ∨ (h + 960 ≤ q.toNat ∧ q.toNat < h + 1056) →
      ¬ (pool2σ σ h).own q := by
    intro q hq ho
    replace ho := ho.resolve_right fun hr => by have := rgN hr (by omega); omega
    rcases hq with hq | hq | hq | hq | hq
    · exact ho.1.1.1.2.1 (rgN' (by omega) (by omega))
    · exact ho.1.1.2.1 (rgN' (by omega) (by omega))
    · exact ho.1.2.1 (rgN' (by omega) (by omega))
    · exact ho.2.1 (rgN' (by omega) (by omega))
    · exact ho.2.1 (rgN' (by omega) (by omega))
  have hstk : ∀ q : BitVec 64, h ≤ q.toNat → q.toNat < h + 1056 → ¬ scratchRet m S q := fun q h1 h2 hs' =>
    hpre.2.2.2.1 q hs' (hfree q h1 h2).1
  have htake : ∀ p, (pool2σ σ h).own p → σ.own p := fun p h' => h'.elim (fun h' => h'.1.1.1.1) fun hr => by
    have := rgN hr (by omega)
    exact (hfree p (by omega) (by omega)).1
  -- Both workers' `Once` words are `1`: no thread has started.
  have honce : ∀ i < 2, ¬ WordAt m'.dmem (onceAddr (BitVec.ofNat 64 (h + 672)) i) 4 0 := fun i hi' ho => by
    unfold onceAddr at ho
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact absurd (WordAt.eq (at_ (a := 672) (o := 8) st.o0) ho) (by decide)
    · exact absurd (WordAt.eq (at_ (a := 672) (o := 32) st.o1) ho) (by decide)
  have hpm : ∀ q, PoolMem (BitVec.ofNat 64 (h + 16)) (BitVec.ofNat 64 (h + 672)) 2 m'.dmem q →
      (h + 16 ≤ q.toNat ∧ q.toNat < h + 656) ∨ (h + 672 ≤ q.toNat ∧ q.toNat < h + 720) := fun q hq => by
    rcases hq.2 with hq | hq | ⟨i, hi', ho, -⟩
    · have := rgN (A := h + 16) (n := 640) hq (by omega); omega
    · have := rgN (A := h + 672) (n := 48) hq (by omega); omega
    · exact absurd ho (honce i hi')
  have hthr : (pool2σ σ h).thr 1 = BitVec.ofNat 64 (h + 736) := by simp [pool2σ, wthr]
  have htls : (pool2σ σ h).tls 1 = BitVec.ofNat 64 (h + 800) := by simp [pool2σ, wtls, Nat.add_assoc]
  have htls0 : (pool2σ σ h).tls 0 = BitVec.ofNat 64 tlsBase := by simp [pool2σ, wtls]
  have hrec : ∀ q, InRange ((pool2σ σ h).thr 1) threadBytes q → h + 736 ≤ q.toNat ∧ q.toNat < h + 784 := fun q hq => by
    rw [hthr] at hq
    have := rgN (n := 48) hq (by omega); omega
  have hcell : scratchCell ((pool2σ σ h).tls 1) 0 = BitVec.ofNat 64 (h + 800) := by
    rw [htls, scratchCell, BitVec.add_zero]
  have hcellR : ∀ q, InRange (scratchCell ((pool2σ σ h).tls 1) 0) scratchCellBytes q → h + 800 ≤ q.toNat ∧ q.toNat < h + 840 :=
    fun q hq => by
      rw [hcell] at hq
      have := rgN (n := 40) hq (by omega); omega
  have hoff : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ 0x100 → InRange ((pool2σ σ h).tls 1 + BitVec.ofNat 64 o) n q →
      h + 800 + o ≤ q.toNat ∧ q.toNat < h + 800 + o + n := fun {o n q} ho hq => by
    rw [htls, ← BitVec.ofNat_add] at hq
    exact rgN hq (by omega)
  have hloc : ∀ l ∈ startLocals, ∀ q, InRange ((pool2σ σ h).tls 1 + addrOf l.1) l.2 q →
      h + 800 + 0x90 ≤ q.toNat ∧ q.toNat < h + 1056 ∧ (q.toNat < h + 952 ∨ h + 960 ≤ q.toNat) := fun l hl q hq => by
    obtain ⟨o, h1, h2, h4, h3⟩ := host_startLocals l hl
    rw [h3] at hq
    have := hoff h2 hq
    omega
  have hid1 : ∀ q, InRange ((pool2σ σ h).tls 1 + addrOf workerIdDtpoffLabel) 8 q →
      h + 800 + 0x80 ≤ q.toNat ∧ q.toNat < h + 800 + 0x88 := fun q hq => by
    rw [host_wid] at hq
    have := hoff (o := 0x80) (by decide) hq
    omega
  have hid0 : ∀ q, InRange ((pool2σ σ h).tls 0 + addrOf workerIdDtpoffLabel) 8 q →
      0x30000080 ≤ q.toNat ∧ q.toNat < 0x30000088 := fun q hq => by
    rw [host_wid, htls0, show BitVec.ofNat 64 tlsBase + 0x80#64 = BitVec.ofNat 64 0x30000080 by decide] at hq
    exact rgN hq (by decide)
  have hword : ∀ q, ThreadWord (pool2σ σ h).tls 1 q → h + 800 + 0x80 ≤ q.toNat ∧ q.toNat < h + 1056 ∧
      (q.toNat < h + 952 ∨ h + 960 ≤ q.toNat) := fun q hq => by
    rcases hq with hq | ⟨-, l, hl, hq⟩
    · have := hid1 q hq; omega
    · have := hloc l hl q hq; omega
  have hstat : ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → 0x9200 ≤ q.toNat ∧ q.toNat < 0x9300 := fun l hl q hq => by
    obtain ⟨a, h1, h2, h3⟩ := host_startStatics l hl
    rw [h3] at hq
    have := rgN hq (by omega)
    omega
  have hstart : ∀ q, StartMem (pool2σ σ h) 2 (pool2σ σ h).tls q → (h + 736 ≤ q.toNat ∧ q.toNat < h + 784) ∨
      (h + 800 + 0x90 ≤ q.toNat ∧ q.toNat < h + 1056 ∧ (q.toNat < h + 952 ∨ h + 960 ≤ q.toNat)) ∨ (0x9200 ≤ q.toNat ∧ q.toNat < 0x9300) := by
    rintro q (⟨i, h1, h2, hq | ⟨l, hl, hq⟩⟩ | ⟨l, hl, hq⟩)
    · obtain rfl : i = 1 := by omega
      exact .inl (hrec q hq)
    · obtain rfl : i = 1 := by omega
      exact .inr (.inl (hloc l hl q hq))
    · exact .inr (.inr (hstat l hl q hq))
  have hbelow := (hi.core hz).below hpre.2.2.1 (show h < 0x20000000 by omega)
  have hlive : ∀ b ∈ (pool2σ σ h).live, ∀ q, InRange b.1 b.2 q → q.toNat < h + 784 := fun b hb q hq => by
    simp only [pool2σ, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · have := rgN hq (by omega); omega
    · have := rgN hq (by omega); omega
    · have := rgN hq (by omega); omega
    · have := hbelow b hb
      rw [inRange_iff (by omega)] at hq
      omega
  have hmapB : ∀ q : BitVec 64, h ≤ q.toNat → q.toNat < h + 1056 → (m'.dmem.get? q).isSome := fun q h1 h2 =>
    hk _ (hfree q h1 h2).2
  have hmapN : ∀ {o n : Nat}, o + n ≤ 1056 → Mapped m'.dmem (BitVec.ofNat 64 (h + o)) n := fun {o n} hon i hi' => by
    have e : (BitVec.ofNat 64 (h + o) + BitVec.ofNat 64 i).toNat = h + o + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    exact hmapB _ (by omega) (by omega)
  have hnw : ∀ {o n : Nat}, o + n ≤ 1056 → NoWrap (BitVec.ofNat 64 (h + o)) n := fun {o n} hon => by
    unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
  have hunm : ∀ q, (m.dmem.get? q).isNone → m'.dmem.get? q = m.dmem.get? q := fun q hu => by
    refine hout q (not_inRange_of_unm hmapP hu) (fun hr => ?_) (fun hr => ?_) (not_inRange_of_unm hmapC hu)
    · rw [inRange_iff (by rw [hhw]; omega), hhw] at hr
      have := (hfree q hr.1 hr.2).2
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · obtain ⟨v, hwv, -⟩ := hi.threads
      obtain ⟨e, hl⟩ := eq_add_of_inRange hr
      have : (m.dmem.get? q).isSome := by
        rw [e]
        by_cases h8 : (q - bumpW).toNat < 8
        · exact hi.bump.1 _ h8
        · have := hwv.1 ((q - bumpW).toNat - 8) (by omega)
          rwa [show thrW + BitVec.ofNat 64 ((q - bumpW).toNat - 8) = bumpW + BitVec.ofNat 64 (q - bumpW).toNat by
            rw [show thrW = bumpW + BitVec.ofNat 64 8 by decide, addr_add]; congr 2; omega] at this
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  refine ⟨⟨⟨hs, ⟨h + 1056, hI⟩, hL, fun q hq => ?_, fun _ h' => .inl (htake _ h'), ?_, rfl, rfl⟩,
    htls0.trans hi.tls0.symm, fun _ h' => .inl (htake _ h'),
    fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)), ?_, by rw [BitVec.toNat_ofNat]; omega,
    ⟨_, by decide, at_ (a := 16) (o := 256) st.en⟩, fun _ => stdUsable_frame hi.tls0 hstd fun q hq => ?_, fun q hq => ?_,
    ⟨by simp [pool2σ, poolBytes], by simp [pool2σ, workerBytes], fun i hi' ho => absurd ho (honce i hi'), fun i h1 h2 => ?_⟩,
    fun i h1 h2 => ?_, ⟨⟨fun q hq w hw hin => ?_, fun w h1 h2 => ?_⟩, fun i h1 h2 h0 => ?_⟩, fun q _ hu => by rw [hunm q hu]; exact hu, fun b hb hn q hq => .inl ?_⟩,
    fun q hq ho => ?_⟩
  · -- Memory changed only in the runtime's memory, `POOL` and `COUNTER`.
    refine hout q (fun hr => hq (.inr (.inr (.inl (.inl (by rw [host_pool]; exact hr)))))) (fun hr => ?_) (fun hr => ?_)
      fun hr => hq (.inr (.inr (.inl (.inr ⟨by decide, _, counter_mem _, by rw [host_counter]; exact hr⟩))))
    · rw [inRange_iff (by rw [hhw]; omega), hhw] at hr
      exact hq (.inl (hfree q hr.1 hr.2).1)
    · obtain ⟨e, hl⟩ := eq_add_of_inRange hr
      exact hq (.inl (by rw [e]; exact hi.ownBump _ hl))
  · -- The GOT slots, apart from the new blocks (the runtime's bytes before).
    obtain ⟨hg1, hg2, hg3⟩ := hpre.2.2.2.2.1
    refine ⟨fun l hl => ⟨(hg1 l hl).1.of_agree fun i hi' => hnotW _ (.inr ⟨l, hl, i, hi', rfl⟩), (hg1 l hl).2.1,
      fun i hi' ho => (hg1 l hl).2.2 i hi' (htake _ ho)⟩, fun b hb => ?_, hg3⟩
    have hnew : ∀ o n, o + n ≤ 1056 → GotApart (BitVec.ofNat 64 (h + o)) n := fun o n hon =>
      gotApart_of_own hpre.2.2.2.2.1 fun i hi' => by
        have e : (BitVec.ofNat 64 (h + o) + BitVec.ofNat 64 i).toNat = h + o + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        exact (hfree _ (by omega) (by omega)).1
    simp only [pool2σ, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · exact hnew 736 48 (by decide)
    · exact hnew 672 48 (by decide)
    · exact hnew 16 640 (by decide)
    · exact hg2 b hb
  · -- The pool between two dispatches.
    unfold PoolAt
    rw [host_pool]
    have hpo := st.po
    have hwk := st.wk
    rw [show BitVec.ofNat 64 h + 16#64 = BitVec.ofNat 64 (h + 16) from (BitVec.ofNat_add h 16).symm] at hpo
    rw [show BitVec.ofNat 64 h + 672#64 = BitVec.ofNat 64 (h + 672) from (BitVec.ofNat_add h 672).symm] at hwk
    rw [show poolDispatchLock = 536 from rfl, show poolPanicLock = 544 from rfl, show poolPanicPayload = 552 from rfl,
      show poolWorkers = 576 from rfl, show poolWorkersLen = 584 from rfl]
    have w1 := at_ (a := 16) (o := 536) st.l1
    have w2 := at_ (a := 16) (o := 544) st.l2
    have w3 := at_ (a := 16) (o := 552) st.pl
    have w4 := at_ (a := 16) (o := 576) hwk
    have w5 := at_ (a := 16) (o := 584) st.wl
    have hP : Mapped m'.dmem (BitVec.ofNat 64 (h + 16)) 640 := hmapN (by omega)
    have hP' : NoWrap (BitVec.ofNat 64 (h + 16)) 640 := hnw (by omega)
    have hW : Mapped m'.dmem (BitVec.ofNat 64 (h + 672)) 48 := hmapN (by omega)
    have hW' : NoWrap (BitVec.ofNat 64 (h + 672)) 48 := hnw (by omega)
    rw [BitVec.add_zero] at hpo
    refine ⟨hpo, st.on, hP, hP', w1, w2, w3, w4, w5, hW, hW', fun q hq => ?_, ?_⟩
    · have := hpm q hq
      exact hmapB q (by omega) (by omega)
    · unfold NoPanic at hnp ⊢
      rw [host_panic] at hnp ⊢
      refine hnp.of_agree fun i hi' => ?_
      have e : (panicW + BitVec.ofNat 64 i).toNat = 0x9800 + i := by
        rw [toNat_add_ofNat _ _ (by simp; omega)]
        simp
      refine hout _ (fun hr => ?_) (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
      · rw [inRange_iff (by decide), e] at hr; simp at hr; omega
      · rw [inRange_iff (by rw [hhw]; omega), e, hhw] at hr; omega
      · rw [inRange_iff (by decide), e] at hr; simp [bumpAddr] at hr; omega
      · rw [inRange_iff (by decide), e] at hr; simp at hr; omega
  · -- std's statics are where nothing is written.
    refine hout q (fun hr => ?_) (fun hr => ?_) (fun hr => ?_) fun hr => ?_
    · have := rgN (A := 0x8800) hr (by decide); omega
    · have := rgN hr (by omega); omega
    · have := rgN (A := 0x10000000) hr (by decide); omega
    · have := rgN (A := 0x9200) hr (by decide); omega
  · -- The pool's memory and the record were the runtime's, are no more, and are off the scratch stack.
    have hq' : (h + 16 ≤ q.toNat ∧ q.toNat < h + 656) ∨ (h + 672 ≤ q.toNat ∧ q.toNat < h + 720) ∨
        (h + 736 ≤ q.toNat ∧ q.toNat < h + 784) := by
      rcases hq with hq | ⟨i, h1, h2, hq⟩
      · have := hpm q hq; omega
      · obtain rfl : i = 1 := by omega
        exact .inr (.inr (hrec q hq))
    exact ⟨.inl (hfree q (by omega) (by omega)).1, hgone q (by omega), hstk q (by omega) (by omega)⟩
  · -- The late worker's record is live.
    obtain rfl : i = 1 := by omega
    rw [hthr]
    refine ⟨by simp [pool2σ, threadBytes], fun he => ?_, fun ho => absurd ho (honce 1 (by decide))⟩
    have := congrArg BitVec.toNat (congrArg Prod.fst he)
    dsimp only at this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · -- The late worker's scratch and words.
    obtain rfl : i = 1 := by omega
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_, fun q hq b hb hin => ?_⟩
    · rw [hcell]
      have hs0 : WordAt m'.dmem (BitVec.ofNat 64 (h + 800)) 8 0 := by
        have := at_ (a := 800) (o := 0) st.s0
        rwa [BitVec.add_zero] at this
      exact ⟨hs0, at_ (a := 800) (o := 8) st.s1, at_ (a := 800) (o := 16) st.s2,
        ⟨0, at_ (a := 800) (o := 24) st.s3, Nat.le_refl _⟩, ⟨1, at_ (a := 800) (o := 32) st.s4, .inr rfl⟩, by decide,
        by unfold NoWrap; decide, fun _ h' => absurd h' (Nat.not_lt_zero _), hmapN (by decide), hnw (by decide)⟩
    · have hq' := hcellR q hq
      refine ⟨.inl (hfree q (by omega) (by omega)).1, hgone q (by omega), hstk q (by omega) (by omega), fun hp => ?_,
        fun j h3 h4 h5 => absurd h5 (by omega)⟩
      have := hpm q hp; omega
    · have hq' := hword q hq
      refine ⟨.inl (hfree q (by omega) (by omega)).1, hmapB q (by omega) (by omega), hgone q (by omega), hstk q (by omega) (by omega),
        fun hp => ?_, fun j h3 h4 hc => ?_⟩
      · have := hpm q hp; omega
      · obtain rfl : j = 1 := by omega
        have := hcellR q hc; omega
    · have := hlive b hb q hin
      rcases hq with hq | hq
      · have := hcellR q hq; omega
      · have := hword q hq; omega
  · -- What a start writes is off both `WORKER_ID` words.
    have := hstart q hq
    have : w = 0 ∨ w = 1 := by omega
    rcases this with rfl | rfl
    · have := hid0 q hin; omega
    · have := hid1 q hin; omega
  · -- The late worker's `WORKER_ID` word does not wrap around.
    obtain rfl : w = 1 := by omega
    rw [host_wid, htls, show (0x80#64 : BitVec 64) = BitVec.ofNat 64 0x80 from rfl, ← BitVec.ofNat_add,
      show h + 800 + 0x80 = h + 928 from Nat.add_assoc _ _ _]
    exact hnw (o := 928) (n := 8) (by decide)
  · -- The late worker's block is not at the address `0`.
    obtain rfl : i = 1 := by omega
    rw [htls] at h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · simp only [pool2σ, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · have := rgN hq (by omega); exact (hfree q (by omega) (by omega)).1
    · have := rgN hq (by omega); exact (hfree q (by omega) (by omega)).1
    · have := rgN hq (by omega); exact (hfree q (by omega) (by omega)).1
    · exact absurd hb hn
  · -- The runtime owns none of the threads' memory.
    have hh := hI.own_heap ho
    rcases hq with ⟨i, hi', ⟨-, -, hw, -⟩ | hq⟩ | ⟨-, hq | ⟨l, hl, hq⟩ | hq | hq⟩
    · exact honce i hi' hw
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · have := hid0 q hq; omega
      · have := hid1 q hq; exact hgone q (by omega) ho
    · have := hstart q hq
      by_cases h9 : q.toNat < 0x9300
      · omega
      · exact hgone q (by omega) ho
    · obtain ⟨a, h1, h2, h3⟩ := host_threadGot l hl
      rw [h3] at hq
      have := rgN hq (by omega)
      omega
    · have e : addrOf startVtableLabel = BitVec.ofNat 64 (imgAt startVtableLabel) := host_img (r := (startVtableLabel, imgAt startVtableLabel)) (by decide +kernel)
      have h1 : imgAt startVtableLabel < 0x21000 := by decide +kernel
      rw [e] at hq
      have := rgN hq (by omega)
      omega
    · have e : addrOf handleVtableLabel = BitVec.ofNat 64 (imgAt handleVtableLabel) := host_img (r := (handleVtableLabel, imgAt handleVtableLabel)) (by decide +kernel)
      have h1 : imgAt handleVtableLabel < 0x21000 := by decide +kernel
      rw [e] at hq
      have := rgN hq (by omega)
      omega

/-! ## The setup's test with two threads -/

/-- The low 7 bits are `112`. -/
theorem and127 {h : Nat} (hh : h < 2 ^ 63) : (BitVec.ofNat 64 h &&& 127#64) - 112#64 = 0#64 ↔ h % 128 = 112 := by
  have e : (BitVec.ofNat 64 h &&& 127#64).toNat = h % 128 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod h 7
  rw [← BitVec.toNat_inj, BitVec.toNat_sub, e]
  simp only [BitVec.toNat_ofNat]
  omega

/-- `POOL`'s setup's test, with `TOPOLOGY`'s words `perf` and `eff` and the bump value `h`: it reaches its stores with RCX `POOL`, RAX `h`, RDX
the bump word and R8 `COUNTER`, memory unchanged; else it aborts. -/
theorem poolTest (hp : NativeRustcX64.Placed libc k) {m : MachineData} {perf eff h : Nat}
    (hperf : WordAt m.dmem topoW 8 perf) (heff : WordAt m.dmem (topoW + 8#64) 8 eff)
    (hbump : WordAt m.dmem bumpW 8 h) (hh : h < 2 ^ 63) {R : MachineState → Prop}
    (hstop : ¬ (perf = 2 ∧ eff = 0 ∧ h % 128 = 112 ∧ h ≤ 0x1ffffbe0) → ∀ st, AtStop st → R st)
    (cont : ∀ st, st.pc = Host.addrOf (k + off 49) → perf = 2 → eff = 0 → h % 128 = 112 → h ≤ 0x1ffffbe0 →
      st.data.dmem = m.dmem → Saved m st.data → reg st.data .rsp = reg m .rsp →
      reg st.data .rcx = poolW → reg st.data .rax = BitVec.ofNat 64 h → reg st.data .rdx = bumpW → reg st.data .r8 = ctrW →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + off 48)⟩ := by
  have hmapT : Mapped m.dmem topoW 16 := fun i hi' => by
    by_cases h8 : i < 8
    · exact hperf.1 i h8
    · have := heff.1 (i - 8) (by omega)
      rwa [addr_add, show 8 + (i - 8) = i by omega] at this
  let env := Env.ofMachine m [(topoW, 16), (bumpW, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmapT, by unfold NoWrap; decide⟩,
      ⟨hbump.1, by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_pair.mpr (by unfold Apart; decide))
  have hm : Match env sPl m := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial
    ⟨by simp only [Env.base_ofMachine_eq]; exact host_topo.symm, trivial⟩ trivial
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_then (blk hp rfl (by simp [pl])) e_pl hwf (fun _ h => nomatch h) hm
    fun st1 hm1 hpc1 => ?_
  have lp : env.load 0 0 8 = BitVec.ofNat 64 perf := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hperf)
  have le : env.load 0 8 8 = BitVec.ofNat 64 eff := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0]; exact heff)
  have lb : env.load 1 0 8 = BitVec.ofNat 64 h := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hbump)
  have room : (BitVec.ofNat 64 0x1ffffbe0 - BitVec.ofNat 64 h) >>> 63 = 0#64 ↔ h ≤ 0x1ffffbe0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have key : (((BitVec.ofNat 64 perf - 2#64 ||| BitVec.ofNat 64 eff) ||| ((BitVec.ofNat 64 h &&& 127#64) - 112#64)) |||
      (BitVec.ofNat 64 0x1ffffbe0 - BitVec.ofNat 64 h) >>> 63) = 0#64 ↔
      BitVec.ofNat 64 perf = 2#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧ h % 128 = 112 ∧ h ≤ 0x1ffffbe0 := by
    rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, and127 hh, room]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨by bv_omega, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨by bv_omega, h2⟩, h3⟩, h4⟩⟩
  have hpc1 := pc_cond (P := ¬ (BitVec.ofNat 64 perf = 2#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧ h % 128 = 112 ∧
    h ≤ 0x1ffffbe0)) hpc1 (by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
        lp, le, lb, show shiftCount Width.W64 63#64 = 63 from rfl]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← not_congr key]
      simp)
  by_cases hab : ¬ (BitVec.ofNat 64 perf = 2#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧ h % 128 = 112 ∧ h ≤ 0x1ffffbe0)
  · rw [ite_eq_left hab] at hpc1
    exact .done _ (hstop (fun ⟨h1, h2, h3⟩ => hab ⟨by rw [h1], by rw [h2], h3⟩) _ ⟨"abort", by simp [stopEntries], hpc1⟩)
  rw [ite_eq_right hab, nxt (i := 48) rfl] at hpc1
  obtain ⟨h1, h2, h3, h4⟩ := Classical.not_not.mp hab
  refine cont st1 hpc1 (eq_of_ofNat64 (WordAt.lt64 hperf) (by decide) h1)
    (eq_of_ofNat64 (WordAt.lt64 heff) (by decide) h2) h3 h4
    (hm1.dmem_eq hwf rfl) (Match.saved hm hm1 hwf rfl (by decide)) (Match.reg_eq hm hm1 rfl rfl)
    ?_ ?_ ?_ ?_
  · show st1.data.regs.get64 .rcx = _
    rw [hm1.regs .rcx _ rfl]
    simp only [Sym.eval]
    exact host_pool
  · show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    simp [Sym.eval, lb]
  · show st1.data.regs.get64 .rdx = _
    rw [hm1.regs .rdx _ rfl]
    simp [Sym.eval]
  · show st1.data.regs.get64 .r8 = _
    rw [hm1.regs .r8 _ rfl]
    simp only [Sym.eval]
    exact host_counter

/-- What the setup with two threads leaves: its post, for some state of the runtime; none of the threads' memory the runtime's; and
`COUNTER` one more. -/
@[expose] def Pool2End (B S : Nat) (σ : RtState) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    (∃ σ' p wp, PoolPost (wrt B) S 0 σ 2 m st.data σ' p wp ∧ ∀ q, WorkerMem σ' wp 2 σ'.tls st.data.dmem q → ¬ σ'.own q) ∧
    ∀ v, WordAt m.dmem ctrW 8 v → WordAt st.data.dmem ctrW 8 ((v + 1) % 2 ^ 64)

/-- **`POOL`'s setup with two threads**, from its stores on (block 69): it returns, with no stop. -/
theorem pool2_run (hp : NativeRustcX64.Placed libc k) {σ : RtState} {m : MachineData} {h : Nat} {R : BitVec 64 → Prop}
    (hpre : RtPre (wrt B) S σ m) (hi : HeapInv σ m.dmem h) (hnp : NoPanic m.dmem) (hmapP : Mapped m.dmem poolW 16)
    (hstkP : ∀ p, InRange poolW 16 p → ¬ scratchRet m S p) (hga : GotApart (addrOf poolLabel) 16)
    (hstat : StaticsReady S σ (spawnStatics (σ.tls 0)) R m) (hstd : StdUsable (σ.tls 0) m.dmem) (hz : WordAt m.dmem thrW 8 0)
    (h128 : h % 128 = 112) (hroom : h ≤ 0x1ffffbe0)
    {st1 : MachineState} (hpc1 : st1.pc = Host.addrOf (k + off 49)) (hd1 : st1.data.dmem = m.dmem) (hs1 : Saved m st1.data)
    (hsp1 : reg st1.data .rsp = reg m .rsp) (hrcx : reg st1.data .rcx = poolW) (hrax : reg st1.data .rax = BitVec.ofNat 64 h)
    (hrdx : reg st1.data .rdx = bumpW) (hr8 : reg st1.data .r8 = ctrW) :
    Eventually (step1 Host.exe) (Pool2End B S σ m) st1 := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have hbw : bumpW.toNat = 0x10000000 := rfl
  have hcs := hstat.1 _ (counter_mem _)
  have hcn := hstat.2.2 _ (counter_mem _)
  dsimp only at hcs hcn
  rw [host_counter] at hcs hcn
  obtain ⟨vt, hwt, -⟩ := hi.threads
  have hmapB : Mapped m.dmem bumpW 16 := fun i hi' => by
    by_cases h8 : i < 8
    · exact hi.bump.1 i h8
    · have := hwt.1 (i - 8) (by omega)
      rwa [show thrW = bumpW + BitVec.ofNat 64 8 by decide, addr_add, show 8 + (i - 8) = i by omega] at this
  have hfree : ∀ q, InRange (BitVec.ofNat 64 h) 1056 q → σ.own q ∧ (m.dmem.get? q).isSome := fun q hq => by
    rw [inRange_iff (by rw [hhw]; omega), hhw] at hq
    exact hi.free q hq.1 (by show _ < 0x20000000; omega)
  have hwf : (env2 st1.data h).WF := by
    refine Env.wf_of ⟨⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hmapP i hi', by unfold NoWrap; decide⟩,
      ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact (hfree _ (inRange_ofNat hi' (by decide))).2,
        by unfold NoWrap; dsimp only; rw [hhw]; omega⟩,
      ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hmapB i hi', by unfold NoWrap; decide⟩,
      ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hcs.1 i hi', by unfold NoWrap; decide⟩, trivial⟩
      (List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_pair.mpr ?_⟩⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · left; show 0x8800 + 16 ≤ (BitVec.ofNat 64 h).toNat; omega
      · unfold Apart; decide
      · unfold Apart; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · right; show 0x10000000 + 16 ≤ (BitVec.ofNat 64 h).toNat; omega
      · right; show 0x9200 + 8 ≤ (BitVec.ofNat 64 h).toNat; omega
    · unfold Apart; decide
  have hm : Match (env2 st1.data h) sPool2 st1.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨by simpa [Sym.eval, Env.base_ofMachine_eq] using hrcx,
       by simpa [Sym.eval, Env.base_ofMachine_eq] using hrax,
       by simpa [Sym.eval, Env.base_ofMachine_eq] using hrdx,
       by simpa [Sym.eval, Env.base_ofMachine_eq] using hr8, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [pl1])) e_pl1 hwf (fun _ h => nomatch h) hpc1 hm
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 49) rfl] at hpc2
  have hst := stores_of e_pl1 hm2
  have hc : ∀ v, WordAt m.dmem ctrW 8 v → WordAt st2.data.dmem ctrW 8 ((v + 1) % 2 ^ 64) := fun v hv =>
    counter_of e_pl1 hm2 (by rw [hd1]; exact hv)
  have hout : outS h m.dmem st2.data.dmem := by
    have := outS_of e_pl1 hm2 (by omega) hwf
    rwa [hd1] at this
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq =>
    hm2.kept hwf q (by rw [Env.ofMachine_mem0, hd1]; exact hq)
  -- What the setup writes is the runtime's, `POOL` or `COUNTER`: never the return address nor a GOT slot.
  have hnotW : ∀ q, (scratchRet m S q ∨ ∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) →
      st2.data.dmem.get? q = m.dmem.get? q := by
    intro q hq
    have hno : ¬ σ.own q := by
      rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
      · exact hpre.2.2.2.1 q hq
      · exact (hpre.2.2.2.2.1.1 l hl).2.2 i hi'
    refine hout q (fun hr => ?_) (fun hr => hno (hfree q hr).1) (fun hr => hno ?_) (fun hr => ?_)
    · rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
      · exact hstkP q hr hq
      · exact hga l hl i hi' (by rw [host_pool]; exact hr)
    · obtain ⟨e, hl⟩ := eq_add_of_inRange hr
      rw [e]
      exact hi.ownBump _ hl
    · rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
      · exact (hcn q hr).1 hq
      · exact hcs.2.2 l hl i hi' hr
  have hslot : ∀ i < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi' =>
    hnotW _ (.inl (slot_scratchRet hpre.1 hi'))
  refine Eventually.mono (ret1 hp (i := 50) rfl (by simp [plr]) e_plr rfl rfl rfl (by decide) hpc2
    (stackOk_zero hpre.1) ((Match.reg_eq hm hm2 rfl rfl).trans hsp1) hslot)
    fun st3 ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, ?_, by rw [h3]; exact hc⟩
  have hs3 : Saved m st3.data := hs1.trans ((Match.saved hm hm2 hwf rfl (by decide)).trans h5)
  rw [← h3] at hst hout hk2 hnotW
  exact ⟨_, _, _, pool2_post hpre hi hroom hnp hmapP hcs.1 hz h128 hstd hs3 hk2 hout hnotW hst⟩

/-- `POOL`'s setup, run from its entry: with two performance workers, room in the heap and the next block at a multiple of 128 it returns, with no
stop (`Pool2End`); else it stops. -/
theorem pool_run (hp : NativeRustcX64.Placed libc k) {dt : Nat} {σ : RtState} {T : Nat} {m : MachineData}
    (hpre : PoolInitPre (wrt B) S (BitVec.ofNat 64 tlsBase) dt σ T m) :
    Eventually (step1 Host.exe) (fun st ↦ (T = 2 ∧ Pool2End B S σ m st) ∨
      (AtStop st ∧ ¬ (T = 2 ∧ WordAt m.dmem topoW 8 2 ∧ ∃ h, h % 128 = 112 ∧ h ≤ 0x1ffffbe0 ∧ WordAt m.dmem bumpW 8 h)))
      ⟨m, Kraken.label! poolInitLabel⟩ := by
  obtain ⟨hpre, -, hno, -, htop, -, -, hnp, -, -, hmapP, -, hstkP, hga, h2, -⟩ := hpre
  replace hstkP := fun p hp => (hstkP p hp).1
  rw [host_pool] at hmapP hstkP
  obtain ⟨perf, eff, hperf, heff, -, hT, -⟩ := htop
  rw [host_topo] at hperf heff
  obtain ⟨h, hi⟩ := hpre.2.1
  have hhi : h ≤ 0x20000000 := hi.hi
  rw [show Kraken.label! poolInitLabel = Host.addrOf (k + off 48) from lbl hp rfl]
  refine poolTest hp hperf heff hi.bump (by omega)
    (fun hn st' hs' => .inr ⟨hs', fun ⟨h1, h3, h', h4, h5, h6⟩ => hn (by
      have := WordAt.eq hperf h3
      have := WordAt.eq hi.bump h6
      omega)⟩)
    fun st1 hpc1 hp1 he0 h128 hroom hd1 hs1 hsp1 hrcx hrax hrdx hr8 => ?_
  subst hp1 he0
  obtain rfl : T = 2 := hT
  obtain ⟨-, -, hstd, hstat, -⟩ := h2 (by decide)
  exact (pool2_run hp hpre hi hnp hmapP hstkP hga hstat hstd (hi.noWorker (hno 1 (by decide))) h128 hroom hpc1 hd1 hs1 hsp1
    hrcx hrax hrdx hr8).mono fun _ h' => .inl ⟨rfl, h'⟩

/-- **`POOL`'s setup meets its contract**, for the witness's runtime. -/
theorem poolInit_spec (hp : NativeRustcX64.Placed libc k) : PoolInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase) 0 := fun σ T m hpre =>
  (pool_run hp (dt := 0) (T := T) (σ := σ) hpre).mono fun st h => by
    rcases h with ⟨rfl, h1, h2, ⟨σ', p, wp, h3, -⟩, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h1, h2, σ', p, wp, h3⟩
    · exact .inr h

/-- **With two performance workers, room in the heap and the next block at a multiple of 128, the setup returns.** -/
theorem pool2_returns (hp : NativeRustcX64.Placed libc k) {dt : Nat} {σ : RtState} {m : MachineData} {h : Nat}
    (hpre : PoolInitPre (wrt B) S (BitVec.ofNat 64 tlsBase) dt σ 2 m)
    (hperf : WordAt m.dmem topoW 8 2) (hb : WordAt m.dmem bumpW 8 h) (h128 : h % 128 = 112) (hroom : h ≤ 0x1ffffbe0) :
    Eventually (step1 Host.exe) (Pool2End B S σ m) ⟨m, Kraken.label! poolInitLabel⟩ :=
  (pool_run hp hpre).mono fun st h' => by
    rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact h'
    · exact absurd ⟨rfl, hperf, h, h128, hroom, hb⟩ h'

end

end

end ProverAsm.Runtime.LibcWitness
