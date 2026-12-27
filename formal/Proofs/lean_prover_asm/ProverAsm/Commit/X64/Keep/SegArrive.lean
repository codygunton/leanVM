module

public import ProverAsm.Commit.X64.Keep.HashedMem
public import ProverAsm.Commit.X64.Keep.SameRep
public import ProverAsm.Commit.X64.Keep.SegSwap
public import ProverAsm.Commit.X64.Keep.SegXadd
public import ProverAsm.Commit.X64.Complete.Step8
public import ProverAsm.Heavy
import all ProverAsm.Commit.X64.Absorb.CX

/-!
# From the claimed flag through `complete`'s first `lock xadd`

One call of `absorb`, entered at `m0`, has set its block's flag and is at `Absorb.cXs`. This file runs it to
`complete`'s first `lock xadd`, and through that instruction. No other call takes a step in this run.

- `Absorb.cXs_stepR`: `Absorb.cXs_step` under any step relation that takes `absorb`'s own steps (`LiftO`).
- `eventually_callFrame`: a confined run (`step0In`) that calls no `calloc` leaves each byte off its write set as it
  was. A `calloc` step does not have this property: its writes to the runtime's memory are not in the write set.
  `noAlloc` is the runtime that takes no such step. The runs from `cS` are proved for each runtime, so they hold for
  `noAlloc`, and `step0In_alloc` gives them back for the first runtime.
- `cXs_to_xaddW`: from `cXs` to the `lock xadd`, confined, with the memory at `complete`'s entry (`RepMem`), the
  bytes that the run leaves as they were, and two facts of the memory at `cXs`: the nodes and the counters are as at
  `m0`, and the flags' block is off the stack. Or `complete` returned with no `lock xadd`: then the block's group is
  the whole level of the cut. `cXs_to_xaddRep` says nothing more of that end.
- `xadd_arrive`: at a `lock xadd` of a group the model's claim stands at, the machine is at an atomic access to the
  unit's counter. One machine step gives memory that represents the model's builder after two of the claim's steps, the
  climb and the arrival.
- `XaddCall.arrive`: the same for `complete`'s first `lock xadd` in a call from `absorb`.
- `ret_repMem`: at a return for a whole level, memory represents the model's builder after the same two steps: the
  climb goes to the root and leaves the task done, and the second step changes nothing (`runAbsorb_whole`).
- `cXs_to_arriveW`: the run with that step, or that return, at its end. Memory is as at `cXs`, off the stack, the nodes
  and the counters. `cXs_to_arrive` says nothing more of the return.

The nodes and the counters are compared with `absorb`'s entry `m0`. This needs that no other claim writes them after
`m0`. The premise holds here because the run has no other call's steps. A proof for concurrent claims needs another
anchor: it is not in this file.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open LeanVM.Parameters

@[expose] public section

/-- The walks re-run without the header's `OnceLock` have the same leaves: they do not read it, and store to neither the
builder nor `memcpy`'s slot. -/
theorem wXsGap : runGap headGap code (jumpTable code) cuts cXs.i cXs.S =
    run code (jumpTable code) cuts cXs.i cXs.S := by
  rw [wXs]; decide +kernel
theorem wXsP303Gap : runGap headGap code (jumpTable code) cuts 303 wXs.S0 =
    run code (jumpTable code) cuts 303 wXs.S0 := by
  rw [wXsP303]; decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **After the swap** (`cXs_step`), under any step relation that takes `absorb`'s own steps (`LiftO`): from `cXs`, a
panic if the old flag was set, else `cS`. The steps write the stack alone. -/
theorem cXs_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : LiftO S m0 tr)
    (hp : NativeRustcX64.Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cXs
      (PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    Eventually tr (fun s ↦ AtStop s ∨
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
        (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s (rtRel σ0.own)) s0 := by
  have hrt := apre_rt h
  obtain ⟨hlow, h27, hPS⟩ := hA.p
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  -- the walk stores to the frame alone, and does not read the `OnceLock`
  have hfit := headGap_fits (k := k) (A := cXs) (d := s0.data) hreg rfl
  have hin := headGap_in (k := k) (A := cXs) (d := s0.data) hrt hS hreg
  refine At2.walkGap hlift hp hA hfit hin (cuts := cuts) (jt := jumpTable code) (wXsGap.trans wXs)
    ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun s ⟨hm, _, hpc⟩ ↦ (panic_walkGap hlift hp hA.wf wXs_noRet hfit (wXsP303Gap.trans wXsP303) hpc hm
    hin).monoR fun _ h ↦ .inl ⟨_, by simp [stopEntries], h⟩, fun s ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  -- the old flag was clear
  have hc1 := hc.1
  simp only [SBool.eval, Sym.eval, Bool.not_eq_false'] at hc1
  change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 48) (g 48)) (BitVec.ofNat 64 0) = true at hc1
  rw [flag_test, hlow] at hc1
  have hd : done (first >>> (g 25).toNat) = false := by
    rw [← h27]
    cases hdi : done (g 27).toNat
    · rfl
    · rw [hdi] at hc1; exact absurd hc1 (by decide)
  obtain ⟨hd', h24f, hdf, hsh, hbl, hon, hkx⟩ := hPS hd
  have hso : SameOutside s0.data.dmem s.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eS_ww
  have hk : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
  refine .done _ (.inr ⟨_, hA.nextF (B := cS) hm hpc (k0 := 18) (σ := []) (p := 3) (lim := limF) eS_ok
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) eS_cov h)) .inr) ?_⟩)
  rw [show gOf [] (cXs.envAt k g s0.data) = g from funext fun _ ↦ rfl]
  exact ⟨hd', h24f, (df_leaf hm).trans hdf, hsh, hbl, hon.of_same hrt hso hk (once_off h) rfl,
    fun a ha hm0 ↦ (hso a (xa_off h (xn_xa ha))).trans (hkx a ha hm0)⟩

end

end

end ProverAsm.Commit.X64.Absorb

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## A confined run without `calloc` -/

/-- **The runtime `rt` from which a claim takes no call of `calloc`.** Its `pre` holds of no state, and all else is
`rt`'s. A step of `step0In` reads `pre` only in its `calloc` case (`Runtime.Takes`), and the other cases read only the
budget. So each step for `noAlloc rt` is one of those other cases, with the same premises for `rt`: it is a step for
`rt`, and a run lifts back step by step (`step0In_alloc`, `Eventually.of_imp`). The lift needs no fact about the
allocator. That a run exists without `calloc` is what the theorems for each runtime prove when they are used at
`noAlloc rt`. -/
def noAlloc (rt : Runtime) : Runtime := { rt with pre := fun _ ↦ False }

/-- A call that writes `D` and its own stack writes only within a set that holds both. -/
theorem upToScratch_frame {S : Nat} {Q : MachineData → MachineData → Prop} {m m' : MachineData}
    {D Wr : BitVec 64 → Prop} (hu : UpToScratch S Q m m')
    (hQ : ∀ m2, Q m m2 → SameOutside m.dmem m2.dmem D) (hW : ∀ q, D q ∨ scratch m S q → Wr q) :
    SameOutside m.dmem m'.dmem Wr := by
  obtain ⟨⟨d, hd, hs⟩, -⟩ := hu
  exact fun q hq ↦ (hs q fun h ↦ hq (hW q (.inr h))).trans (hQ _ hd q fun h ↦ hq (hW q (.inl h)))

section
variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}

/-- **A confined step that is no call of `calloc` writes only within its write set.** -/
theorem step0In_frame (h : step0In Host.exe (noAlloc rt) Rd Wr s P) :
    step0In Host.exe (noAlloc rt) Rd Wr s fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem Wr := by
  rcases h with h | (⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩) | ⟨S, σ, hb, -⟩
  · exact .inl (step1Acc_iff.mp (step1Acc_frame (step1Acc_iff.mpr h)))
  · exact .inr (.inl (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦
      ⟨h7 s' hr, upToScratch_frame hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6⟩⟩))
  · exact .inr (.inl (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦
      ⟨h6 s' hr, upToScratch_frame hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h5⟩⟩)))
  · exact .inr (.inl (.inr (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦
      ⟨h7 s' hr, upToScratch_frame hr.2.2.1 (fun _ hq ↦ hq.2.2.1) h6⟩⟩))))
  · exact .inr (.inl (.inr (.inr (.inr ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦
      ⟨h6 s' hr, fun q hq ↦ hr.2.2.1.2.1 q fun hs ↦ hq (h5 q hs)⟩⟩))))
  · exact (show False from hb.2).elim

/-- A confined step that is no call of `calloc` is one for each runtime with the same budget. -/
theorem step0In_alloc (h : step0In Host.exe (noAlloc rt) Rd Wr s P) : step0In Host.exe rt Rd Wr s P := by
  rcases h with h | h | ⟨S, σ, hb, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact (show False from hb.2).elim

/-- **A confined run without `calloc` leaves every byte outside its write set as it was.** -/
theorem eventually_callFrame (h : Eventually (step0In Host.exe (noAlloc rt) Rd Wr) P s) :
    Eventually (step0In Host.exe (noAlloc rt) Rd Wr)
      (fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem Wr) s := by
  induction h with
  | done s h => exact .done _ ⟨h, fun _ _ ↦ rfl⟩
  | step s mid h _ ih =>
    exact .step _ _ (step0In_frame h) fun s1 ⟨hm, hs⟩ ↦
      (ih s1 hm).monoR fun _ ⟨hp, hs'⟩ ↦ ⟨hp, fun q hq ↦ (hs' q hq).trans (hs q hq)⟩

end

/-! ## The `lock xadd` -/

/-- A group from which `complete` is safe is written. -/
theorem completeOk_written {π : KeccakState → KeccakState} {fuel L F n : Nat} {st : Builder}
    (h : Builder.CompleteOk π (fuel + 1) st L F n) : ∀ i, F ≤ i → i < F + n → (st.nodes L i).isSome := h.1

section
open ProverAsm.Commit.X64.Complete

/-- **The `lock xadd` of a group the model's claim stands at, in memory.** The call `c` of `complete` is pinned to its
entry's builder `B`, which the memory at its entry represents (`hr`). It is at the `lock xadd` for the group of `n`
nodes of the level `L` from `F` (ghosts `20`, `21`, `22`), all written in `B` (`hin`). Then:

- the machine is at an atomic access to the counter of the unit that the model's arrival counts;
- one machine step gives `XAt` for the model's climb and arrival, and memory that represents the builder after them;
- a byte off the stack, the nodes and the counters is as at `complete`'s entry, before and after the step. -/
theorem xadd_arrive [Host] {kq : Nat}
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {c : Call} {B : Builder}
    (hpin : c.pin = (· = B)) (hst : c.st = B) (hp : PreC c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 kq c.m0 fsz c.Out c.Hx Complete.cX c.PX g s) {fuel L F n : Nat} (h20 : (g 20).toNat = n)
    (h21 : (g 21).toNat = L) (h22 : (g 22).toNat = F) (hin : ∀ i, F ≤ i → i < F + n → (B.nodes L i).isSome)
    {base : BitVec 64} {uptr : Nat → BitVec 64} {d0 : DataMem} (hbase : c.np = base)
    (hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j) (hr : RepMem base uptr c.N c.cut d0 c.m0.dmem B) :
    AtomicAt Host.exe [(unitAddr uptr (L + Builder.climbHeight 4 n) ((F >>> Builder.climbHeight 4 n) /
        min unitNodes (c.N >>> (L + Builder.climbHeight 4 n))), 8)] s ∧
      step1 Host.exe s fun s' ↦
        XAt kq c (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) B).1
            (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) B).2 s' ∧
          RepMem base uptr c.N c.cut d0 s'.data.dmem (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) B).1 ∧
          ∀ a, ¬ scratch c.m0 c.S a → ¬ InBuilder base uptr c.N c.cut a →
            s'.data.dmem.get? a = c.m0.dmem.get? a ∧ s.data.dmem.get? a = c.m0.dmem.get? a := by
  obtain ⟨⟨⟨-, -, fuel', stc, hG, h23, h24, -, hM, hF⟩, h31, -, h33, h40, -⟩, -, -, -, h39⟩ := hA.p
  have hB : stc = B := (congrFun hpin stc).mp hG.2.2.2.2.2.2.2.2
  subst hB
  obtain ⟨hLN, -, -, -, hHN⟩ := hp.group_bounds hG
  obtain ⟨-, -, -, -, ⟨kk, hk⟩, hFn, -, hne, -⟩ := hG
  simp only [h20, h21, h22] at h23 h24 h33 hM hF hk hFn hne hLN hHN
  simp only [h23] at h24 h33 hM hF
  simp only [h24] at h31
  rw [h33, h31] at h40
  -- the climb keeps every written node
  have hh : Builder.climbHeight 4 n ≤ kk := by
    rcases climbHeight_le n with e | e
    · have e2 : Nat.log2 n = kk := by rw [hk, Nat.log2_two_pow]
      omega
    · have := Nat.two_pow_pos kk
      omega
  have hdn : 2 ^ Builder.climbHeight 4 n ∣ n := by
    have := Nat.pow_dvd_pow 2 hh
    rwa [← hk] at this
  have hw : Builder.Grows stc (stc.climb keccakF1600 L F n (Builder.climbHeight 4 n)) :=
    (Builder.climb_written (π := keccakF1600) (Builder.climbHeight 4 n) L F n stc
      (Nat.dvd_trans hdn (Nat.dvd_of_mod_eq_zero hFn)) hdn hin).1
  have hg0 : ∀ j i, (c.st.nodes j i).isSome →
      ((stc.climb keccakF1600 L F n (Builder.climbHeight 4 n)).nodes j i).isSome :=
    fun j i hi ↦ hw j i (by rw [← hst]; exact hi)
  have hR : RepMem base uptr c.N c.cut d0 c.m0.dmem c.st := by rw [hst]; exact hr
  have hout := (repMem_of_mem hp hbase hups hR hM hF hg0).2
  -- the arrival writes no node
  have hlan : stc.lanes = 4 := by rw [← hst]; exact (hp.shape.choose_spec).2.2.2
  have hwid : n ≠ stc.width L := by
    show n ≠ stc.numLeaves >>> L
    rw [← hst]; exact hne
  have hrd := round_absorbStep (fuel := fuel) (F := F) hlan hwid
  dsimp only at hrd
  have e : runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) stc =
      absorbStep keccakF1600 (absorbStep keccakF1600 (.node (fuel + 1) L F n) stc).2
        (absorbStep keccakF1600 (.node (fuel + 1) L F n) stc).1 := rfl
  have hnodes : (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) stc).1.nodes =
      (stc.climb keccakF1600 L F n (Builder.climbHeight 4 n)).nodes :=
    congrArg (fun q ↦ q.1.nodes) (e.trans hrd)
  have hg2 : ∀ j i, (c.st.nodes j i).isSome →
      ((runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) stc).1.nodes j i).isSome :=
    fun j i hi ↦ by rw [hnodes]; exact hg0 j i hi
  refine ⟨?_, step1_mono (xat_of_xadd (fuel := fuel) hpq hpin hp hA h20 h21 h22) fun s' hx ↦ ?_⟩
  · -- the counter's address
    obtain ⟨k', sz, o, x, a1, a2, a3, a4⟩ := xadd_atomic hpq hA
    refine ⟨k', _, sz, a1, a2, a3, _, List.mem_singleton_self _, rfl, a4.trans ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -, -⟩ := hp.b
    have hlen' : c.ups.length = Nat.log2 c.N + 1 := hlen
    rw [h39, h24, h40, hups (L + Builder.climbHeight 4 n) (by omega)]
    rfl
  · obtain ⟨h1, h2⟩ := xat_repMem hp hx hbase hups hR hg2
    exact ⟨hx, h1, fun a ha hb ↦ ⟨h2 a ha hb, hout a ha hb⟩⟩

end

/-- **`complete`'s first `lock xadd`, in memory** (`xadd_arrive`): in a call from `absorb` for the block `xs` from row
`first` of `st`, whose entry memory represents the block's hashed builder, the group is the block's nodes at the cut.
The model's claim is at `.node 64` of that group. -/
theorem XaddCall.arrive [Host] {kq Sc S0 : Nat} {m0 : MachineData} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {first : Nat} {xs : List K} {Ret : MachineState → Prop} {c : Complete.Call}
    {s : MachineState} (hx : XaddCall kq Sc S0 m0 st np up ups first xs Ret c s)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hC : Absorb.HashedOk st first xs) {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    (hr : RepMem np uptr N cut d0 c.m0.dmem (Absorb.hashedSt st first xs))
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) :
    let n := (rowsOf st.leaves.rowBytes xs).length >>> st.cut
    let F := first >>> st.cut
    let L := st.cut + Builder.climbHeight 4 n
    let r := runAbsorb keccakF1600 2 (.node 64 st.cut F n) (Absorb.hashedSt st first xs)
    AtomicAt Host.exe
        [(unitAddr uptr L ((F >>> Builder.climbHeight 4 n) / min unitNodes (N >>> L)), 8)] s ∧
      step1 Host.exe s fun s' ↦ XAt kq c r.1 r.2 s' ∧ RepMem np uptr N cut d0 s'.data.dmem r.1 ∧
        ∀ a, ¬ scratch c.m0 c.S a → ¬ InBuilder np uptr N cut a →
          s'.data.dmem.get? a = c.m0.dmem.get? a ∧ s.data.dmem.get? a = c.m0.dmem.get? a := by
  intro n F L r
  obtain ⟨g, hA, h20, h21, h22⟩ := hx.at_xadd
  rw [hx.n_eq] at h20
  rw [hx.level_eq] at h21
  rw [hx.first_eq] at h22
  have hN : c.N = N := (congrArg Builder.numLeaves hx.st_eq).trans hr.numLeaves_eq
  have hcut : c.cut = cut := (congrArg Builder.cut hx.st_eq).trans hr.cut_eq
  subst hN
  subst hcut
  have hin : ∀ i, first >>> st.cut ≤ i →
      i < first >>> st.cut + (rowsOf st.leaves.rowBytes xs).length >>> st.cut →
      ((Absorb.hashedSt st first xs).nodes st.cut i).isSome :=
    completeOk_written (π := keccakF1600) (fuel := 63) (L := st.cut) (F := first >>> st.cut)
      (n := (rowsOf st.leaves.rowBytes xs).length >>> st.cut) (st := Absorb.hashedSt st first xs) hC.2
  have hpin : c.pin = (· = Absorb.hashedSt st first xs) := by rw [hx.pin_eq, hx.st_eq]
  have hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j := fun j hj ↦ by
    rw [hx.ups_eq] at hj ⊢
    rw [huptr j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact xadd_arrive (B := Absorb.hashedSt st first xs) (fuel := 63) (L := st.cut) (F := first >>> st.cut)
    (n := (rowsOf st.leaves.rowBytes xs).length >>> st.cut) hpq hpin hx.st_eq hx.pre hA h20 h21 h22 hin hx.np_eq
    hups hr

/-! ## The run -/

section
variable [Host] {rt rt' : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData} {ka kq : Nat}

/-- **From the claimed flag to `complete`'s first `lock xadd`, confined**, for a call of `absorb` entered at `m0`: each
step within `Rd` and `Wr`, which hold `segRd` and `segWr`, the machine gets from `cXs` at `s0` to a stop, to `absorb`'s
epilogue after `complete` returned (the block's group was the whole level of the cut), or to the `lock xadd`. There:

- memory at `complete`'s entry represents the block's hashed builder (`XaddCall.repMem`);
- each byte off `segWr` is as at `s0`;
- at `s0` the nodes and the counters were as at `m0`, and the flags' block was off the stack;
- the block has some ghosts (`Absorb.Shape`, `Absorb.Block`).

The last three hold at the epilogue too.

The sets have any set `Nd` of the nodes' bytes that holds the nodes of the block's climb (`blockSet`). -/
theorem cXs_to_xaddN {Nd : BitVec 64 → Prop}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hNd : ∀ q, blockSet st np first xs q → Nd q)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, segRdN S m0 st np up ups first xs Nd q → Rd q)
    (hWr : ∀ q, segWrN S m0 Nd q → Wr q) {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cXs
      (Absorb.PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    let Ret := fun s : MachineState ↦ ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨
      (((Ret s ∧ (rowsOf st.leaves.rowBytes xs).length >>> st.cut = st.numLeaves >>> st.cut) ∨
          ∃ c : Complete.Call, XaddCall kq Sc S0 m0 st np up ups first xs Ret c s ∧
            RepMem np uptr N cut d0 c.m0.dmem (Absorb.hashedSt st first xs)) ∧
        SameOutside s0.data.dmem s.data.dmem (segWrN S m0 Nd) ∧
        (∀ q, Xn m0 st np up ups q → s0.data.dmem.get? q = m0.dmem.get? q) ∧
        (∀ q, HeapAt (merkleHeap (reg m0 .rdi)) s0.data.dmem q → ¬ scratchRet m0 S q) ∧
        ∃ g1, Absorb.Shape st xs g1 ∧ Absorb.Block st first g1)) s0 := by
  intro Ret
  have h1 := eventually_accFrame (Absorb.cXs_stepR (tr := step1Acc (Absorb.leadRdO S m0) (scratchRet m0 S) Host.exe)
    (fun _ _ h ↦ h) hpa h hS hA)
  refine (h1.of_imp fun _ _ hs ↦ .inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono
    (fun q hq ↦ hRd q (.inr (.inr (Absorb.leadRd_block hq)))) (fun q hq ↦ hWr q (.inl hq)) hs))).bindR
    fun s ⟨hs, hso⟩ ↦ ?_
  rcases hs with hs | ⟨g1, hA1⟩
  · exact .done _ (.inl hs)
  obtain ⟨-, -, -, hsh, hbk, ⟨_, ⟨f, nf⟩, -, -, hol, -, hfl, -⟩, hkx⟩ := hA1.p
  -- the memory at `s0`, from the facts at `cS`: the steps between write only the stack
  have hx : ∀ q, Xn m0 st np up ups q → s0.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦
    (hso q (Absorb.xa_off h (Absorb.xn_xa (fp := fp) hq))).symm.trans (hkx q hq (Absorb.xn_mapped h hq))
  have hh : ∀ q, HeapAt (merkleHeap (reg m0 .rdi)) s0.data.dmem q → ¬ scratchRet m0 S q := by
    have e : merkleHeap (reg m0 .rdi) s.data.dmem = merkleHeap (reg m0 .rdi) s0.data.dmem :=
      merkleHeap_hdr _ _ fun q ⟨i, hi, hq⟩ ↦ by rw [hq]; exact hso _ (Absorb.p_mine h hi).2.2.1
    rintro q ⟨b, hbm, hq⟩
    rw [← e, heap_of_onceLock hol, List.mem_singleton] at hbm
    subst hbm
    have hq : InRange f nf q := hq
    have h3 : ¬ scratchRet m0 S (f + BitVec.ofNat 64 (q - f).toNat) := (hfl _ hq).2.2.1
    rwa [← eq_add_of_inRange hq] at h3
  have h3 : Eventually (step0In Host.exe (noAlloc rt') (segRdN S m0 st np up ups first xs Nd)
      (segWrN S m0 Nd))
      (fun s ↦ AtStop s ∨
        (Ret s ∧ (rowsOf st.leaves.rowBytes xs).length >>> st.cut = st.numLeaves >>> st.cut) ∨
        AtXadd kq Sc S0 m0 st np up ups first xs Ret s) s := by
    refine (Absorb.cS_to_intoIn_any (rt' := noAlloc rt') (Rd := segRdN S m0 st np up ups first xs Nd)
      (Wr := segWrN S m0 Nd) hpa h hC hS hbl hleaf hSl hb hHM (by omega) hSc
      (fun q hq ↦ .inr (.inr hq)) (fun q hq ↦ blockWr_segN h hsh hbk hNd hq) hA1).bindR fun s2 hs2 ↦ ?_
    rcases hs2 with hs2 | hs2
    · exact .done _ (.inl hs2)
    · exact into_to_xaddN (rt' := noAlloc rt') hpq (Absorb.apre_rt h) hSc hb hHM hS0 hNd (fun _ h ↦ h) (fun _ h ↦ h) hs2
  have h2 := eventually_callFrame h3
  refine (h2.of_imp fun _ _ hs ↦ step0In_alloc (ProverAsm.Keccak.X64.step0In_mono hRd hWr hs)).monoR
    fun s' ⟨hs', hso'⟩ ↦ ?_
  have hfr : SameOutside s0.data.dmem s'.data.dmem (segWrN S m0 Nd) :=
    fun q hq ↦ (hso' q hq).trans (hso q fun h ↦ hq (.inl h))
  rcases hs' with hs' | hs' | ⟨c, hc⟩
  · exact .inl hs'
  · exact .inr ⟨.inl hs', hfr, hx, hh, g1, hsh, hbk⟩
  · exact .inr ⟨.inr ⟨c, hc, hc.repMem h hsh hbk hrep huptr⟩, hfr, hx, hh, g1, hsh, hbk⟩

/-- `cXs_to_xaddN` for the whole nodes' buffer. -/
theorem cXs_to_xaddW (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, segRd S m0 st np up ups first xs q → Rd q)
    (hWr : ∀ q, segWr S m0 st np q → Wr q) {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cXs
      (Absorb.PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    let Ret := fun s : MachineState ↦ ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨
      (((Ret s ∧ (rowsOf st.leaves.rowBytes xs).length >>> st.cut = st.numLeaves >>> st.cut) ∨
          ∃ c : Complete.Call, XaddCall kq Sc S0 m0 st np up ups first xs Ret c s ∧
            RepMem np uptr N cut d0 c.m0.dmem (Absorb.hashedSt st first xs)) ∧
        SameOutside s0.data.dmem s.data.dmem (segWr S m0 st np) ∧
        (∀ q, Xn m0 st np up ups q → s0.data.dmem.get? q = m0.dmem.get? q) ∧
        (∀ q, HeapAt (merkleHeap (reg m0 .rdi)) s0.data.dmem q → ¬ scratchRet m0 S q) ∧
        ∃ g1, Absorb.Shape st xs g1 ∧ Absorb.Block st first g1)) s0 := by
  obtain ⟨-, ⟨_, hN, -⟩, -⟩ := Absorb.apre_b h
  exact cXs_to_xaddN (Nd := InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1))) hpa hpq h hC hS hbl hleaf hSl hSc hb
    hHM hS0 (fun _ hq ↦ climbSet_buf hN hq) hRd hWr hrep huptr hA

/-- **From the claimed flag to `complete`'s first `lock xadd`, confined**: `cXs_to_xaddW`, a return with no more
said. -/
theorem cXs_to_xaddRep (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, segRd S m0 st np up ups first xs q → Rd q)
    (hWr : ∀ q, segWr S m0 st np q → Wr q) {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cXs
      (Absorb.PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    let Ret := fun s : MachineState ↦ ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨ Ret s ∨
      ((∃ c : Complete.Call, XaddCall kq Sc S0 m0 st np up ups first xs Ret c s ∧
          RepMem np uptr N cut d0 c.m0.dmem (Absorb.hashedSt st first xs)) ∧
        SameOutside s0.data.dmem s.data.dmem (segWr S m0 st np) ∧
        (∀ q, Xn m0 st np up ups q → s0.data.dmem.get? q = m0.dmem.get? q) ∧
        (∀ q, HeapAt (merkleHeap (reg m0 .rdi)) s0.data.dmem q → ¬ scratchRet m0 S q) ∧
        ∃ g1, Absorb.Shape st xs g1 ∧ Absorb.Block st first g1)) s0 := by
  intro Ret
  refine (cXs_to_xaddW hpa hpq h hC hS hbl hleaf hSl hSc hb hHM hS0 hRd hWr hrep huptr hA).monoR fun s hs ↦ ?_
  rcases hs with hs | ⟨⟨hs, -⟩ | hs, hr⟩
  · exact .inl hs
  · exact .inr (.inl hs)
  · exact .inr (.inr ⟨hs, hr⟩)

omit [Host] in
/-- The model's two steps of a group that is a whole level: the climb goes to the root and leaves the task done, and
the second step changes nothing. -/
theorem runAbsorb_whole {π : KeccakState → KeccakState} {fuel L F n : Nat} {b : Builder} (hw : n = b.width L) :
    runAbsorb π 2 (.node (fuel + 1) L F n) b = (Builder.complete π (fuel + 1) b L F n, .done) := by
  show runAbsorb π 1 (absorbStep π (.node (fuel + 1) L F n) b).2 (absorbStep π (.node (fuel + 1) L F n) b).1 = _
  simp only [absorbStep, Builder.complete, ite_eq_left hw]
  exact runAbsorb_done π 1 _

/-- A byte of the nodes' buffer that is no node and no counter of `RepMem`: a builder of `absorb`'s shape does not write
it. -/
theorem buffer_not_written (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) {b : Builder}
    (hbn : b.numLeaves = st.numLeaves) (hbc : b.cut = st.cut) {uptr : Nat → BitVec 64} {N cut : Nat}
    (hN : b.numLeaves = N) (hcut : b.cut = cut) {q : BitVec 64}
    (hbuf : InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) q) (hbq : ¬ InBuilder np uptr N cut q) :
    ¬ BuilderWrites (reg m0 .rdi) np up ups b q := by
  intro hw
  rcases hw with ⟨j, i, hcj, hj, hi, -, hin⟩ | ⟨r, hrm, hin⟩
  · rw [← hN, ← hcut] at hbq
    exact hbq (.inl ⟨j, i, ⟨hcj, hj, hi⟩, by rw [Absorb.nodeAddr_eq np hcj]; exact hin⟩)
  · rw [Absorb.builderRegions_congr _ _ _ _ _ hbn hbc] at hrm
    have hn0 : 0 < (2 * st.numLeaves) >>> st.cut - 1 := by
      have h' := hbuf
      unfold InRange at h'
      omega
    obtain ⟨-, hnw, -, -, -, hap⟩ := Absorb.out_facts h (o := 0) hn0 (Nat.le_of_eq (Nat.zero_add _))
    have e0 : np + BitVec.ofNat 64 (32 * 0) = np := BitVec.add_zero np
    have hap := hap r hrm
    rw [e0] at hnw hap
    have hnb := (Absorb.aRs_off h (Absorb.mem_aRs_of_tail (xs := xs)
      (Absorb.mem_tail_of_none (fp := fp) (List.mem_of_mem_tail hrm)))).1.1
    exact ProverAsm.Runtime.not_inRange_both hap hnw hnb hbuf hin

/-- **`absorb` after `complete` returned, in memory**: it represents the model's builder after the block's `absorb`. A
byte of the nodes' buffer that is no node is as at `absorb`'s entry. -/
theorem ret_repMem (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem} (hrep : RepMem np uptr N cut d0 m0.dmem st)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g s
        (rtRel σ0.own)) :
    RepMem np uptr N cut d0 s.data.dmem (Absorb.absorbSt st first xs) ∧
      ∀ q, InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) q → ¬ InBuilder np uptr N cut q →
        s.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨-, -, -, hsh, hbk, ⟨_, ⟨f, nf⟩, -, -, hol, -⟩, hkp, hB⟩ := hA.p
  have e := Absorb.absorb_hashed st first xs
  have hn : (Absorb.absorbSt st first xs).numLeaves = st.numLeaves := by
    show (st.absorb keccakF1600 first (rowsOf st.leaves.rowBytes xs)).numLeaves = _
    rw [e, Builder.complete_numLeaves, Absorb.hashedSt_numLeaves]
  have hc : (Absorb.absorbSt st first xs).cut = st.cut := by
    show (st.absorb keccakF1600 first (rowsOf st.leaves.rowBytes xs)).cut = _
    rw [e, Builder.complete_cut, Absorb.hashedSt_cut]
  have hgrow : Builder.Grows st (Absorb.absorbSt st first xs) := by
    show Builder.Grows st (st.absorb keccakF1600 first (rowsOf st.leaves.rowBytes xs))
    rw [e]
    exact (Absorb.grows_hashed hsh hbk (Absorb.apre_flags h).1).trans hC.1
  refine ⟨Absorb.repMem_of_writes h hn hc hgrow (hB _ hol) (fun q hq hw ↦ hkp q hq (Absorb.xn_mapped h hq) hw) hrep
    huptr, fun q hbuf hbq ↦ ?_⟩
  have hX : Xn m0 st np up ups q :=
    ⟨(np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)), by simp [builderRegions], hbuf⟩
  exact hkp q hX (Absorb.xn_mapped h hX)
    (buffer_not_written h hn hc (hn.trans hrep.numLeaves_eq) (hc.trans hrep.cut_eq) hbuf hbq)

/-- **From the claimed flag through `complete`'s first `lock xadd`**: `cXs_to_xaddN`, with `XaddCall.arrive` or
`ret_repMem` at its end.

- At the `lock xadd` the machine is at an atomic access to the counter of the unit that the block's group arrives at.
  One machine step then gives memory that represents the block's hashed builder after the model's climb and arrival.
- At `absorb`'s epilogue the group was the whole level. Memory represents the same builder `r.1`, and the model's task
  is done.

In both, memory is as at `s0` off the stack, the nodes and the counters.

The sets have any set `Nd` of the nodes' bytes that holds the nodes of the block's climb (`blockSet`). -/
theorem cXs_to_arriveN {Nd : BitVec 64 → Prop}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hNd : ∀ q, blockSet st np first xs q → Nd q)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, segRdN S m0 st np up ups first xs Nd q → Rd q)
    (hWr : ∀ q, segWrN S m0 Nd q → Wr q) {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cXs
      (Absorb.PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    let Ret := fun s : MachineState ↦ ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)
    let n := (rowsOf st.leaves.rowBytes xs).length >>> st.cut
    let F := first >>> st.cut
    let L := st.cut + Builder.climbHeight 4 n
    let r := runAbsorb keccakF1600 2 (.node 64 st.cut F n) (Absorb.hashedSt st first xs)
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨
      ((∀ q, Xn m0 st np up ups q → s0.data.dmem.get? q = m0.dmem.get? q) ∧
        (∀ q, HeapAt (merkleHeap (reg m0 .rdi)) s0.data.dmem q → ¬ scratchRet m0 S q) ∧
        ((Ret s ∧ r.2 = .done ∧ RepMem np uptr N cut d0 s.data.dmem r.1 ∧
            ∀ q, ¬ scratchRet m0 S q → ¬ InBuilder np uptr N cut q → s.data.dmem.get? q = s0.data.dmem.get? q) ∨
          ∃ c : Complete.Call, XaddCall kq Sc S0 m0 st np up ups first xs Ret c s ∧
            AtomicAt Host.exe
              [(unitAddr uptr L ((F >>> Builder.climbHeight 4 n) / min unitNodes (N >>> L)), 8)] s ∧
            step1 Host.exe s fun s' ↦ XAt kq c r.1 r.2 s' ∧ RepMem np uptr N cut d0 s'.data.dmem r.1 ∧
              ∀ q, ¬ scratchRet m0 S q → ¬ InBuilder np uptr N cut q →
                s'.data.dmem.get? q = s0.data.dmem.get? q))) s0 := by
  intro Ret n F L r
  obtain ⟨-, ⟨_, hN2, -⟩, -⟩ := Absorb.apre_b h
  refine Eventually.monoR (cXs_to_xaddN (Nd := blockSet st np first xs) hpa hpq h hC hS hbl hleaf hSl hSc hb hHM hS0
    (fun _ hq ↦ hq) (fun q hq ↦ hRd q (Or.imp_left (Or.imp_right (hNd q)) hq))
    (fun q hq ↦ hWr q (Or.imp_right (hNd q) hq)) hrep huptr hA)
    fun s hs ↦ ?_
  rcases hs with hs | ⟨⟨⟨g', hr⟩, hwh⟩ | ⟨c, hx, hr⟩, hso, hxn, hh, -⟩
  · exact .inl hs
  · -- `complete` returned: the block's group is the whole level
    have hw : n = (Absorb.hashedSt st first xs).width st.cut :=
      hwh.trans (congrArg (· >>> st.cut) (Absorb.hashedSt_numLeaves st first xs)).symm
    have er : r = (Absorb.absorbSt st first xs, .done) :=
      (runAbsorb_whole (π := keccakF1600) (fuel := 63) (L := st.cut) (F := F) hw).trans
        (congrArg (fun b ↦ (b, AbsorbPc.done)) (Absorb.absorb_hashed st first xs).symm)
    obtain ⟨h1, h2⟩ := ret_repMem h hC hrep huptr hr
    refine .inr ⟨hxn, hh, .inl ⟨⟨g', hr⟩, by rw [er], by rw [er]; exact h1, fun q hq hbq ↦ ?_⟩⟩
    by_cases hbuf : InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) q
    · exact (h2 q hbuf hbq).trans
        (hxn q ⟨(np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)), by simp [builderRegions], hbuf⟩).symm
    · exact hso q fun h' ↦ h'.elim hq fun h' ↦ hbuf (climbSet_buf hN2 h')
  obtain ⟨hat, hstep⟩ := hx.arrive hpq hC hr huptr
  refine .inr ⟨hxn, hh, .inr ⟨c, hx, hat, step1_mono hstep fun s' ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun q hq hbq ↦ ?_⟩⟩⟩
  have hsc : ¬ scratch c.m0 c.S q := fun h' ↦ hq (Finish.callee_stack (Absorb.apre_rt h)
    (by rw [hx.stack_eq]; exact hSc) hx.rsp_eq (Absorb.scratchRet_of_scratch h')).1
  obtain ⟨e1, e2⟩ := h3 q hsc hbq
  by_cases hbuf : InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) q
  · -- in the nodes' buffer, off every node: no step writes it after `m0`
    have hX : Xn m0 st np up ups q :=
      ⟨(np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)), by simp [builderRegions], hbuf⟩
    exact e1.trans ((hx.keep q hX (buffer_not_written h (Absorb.hashedSt_numLeaves st first xs)
      (Absorb.hashedSt_cut st first xs) hr.numLeaves_eq hr.cut_eq hbuf hbq)).trans (hxn q hX).symm)
  · exact (e1.trans e2.symm).trans (hso q fun h' ↦ h'.elim hq fun h' ↦ hbuf (climbSet_buf hN2 h'))

/-- `cXs_to_arriveN` for the whole nodes' buffer. -/
theorem cXs_to_arriveW (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, segRd S m0 st np up ups first xs q → Rd q)
    (hWr : ∀ q, segWr S m0 st np q → Wr q) {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cXs
      (Absorb.PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    let Ret := fun s : MachineState ↦ ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)
    let n := (rowsOf st.leaves.rowBytes xs).length >>> st.cut
    let F := first >>> st.cut
    let L := st.cut + Builder.climbHeight 4 n
    let r := runAbsorb keccakF1600 2 (.node 64 st.cut F n) (Absorb.hashedSt st first xs)
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨
      ((∀ q, Xn m0 st np up ups q → s0.data.dmem.get? q = m0.dmem.get? q) ∧
        (∀ q, HeapAt (merkleHeap (reg m0 .rdi)) s0.data.dmem q → ¬ scratchRet m0 S q) ∧
        ((Ret s ∧ r.2 = .done ∧ RepMem np uptr N cut d0 s.data.dmem r.1 ∧
            ∀ q, ¬ scratchRet m0 S q → ¬ InBuilder np uptr N cut q → s.data.dmem.get? q = s0.data.dmem.get? q) ∨
          ∃ c : Complete.Call, XaddCall kq Sc S0 m0 st np up ups first xs Ret c s ∧
            AtomicAt Host.exe
              [(unitAddr uptr L ((F >>> Builder.climbHeight 4 n) / min unitNodes (N >>> L)), 8)] s ∧
            step1 Host.exe s fun s' ↦ XAt kq c r.1 r.2 s' ∧ RepMem np uptr N cut d0 s'.data.dmem r.1 ∧
              ∀ q, ¬ scratchRet m0 S q → ¬ InBuilder np uptr N cut q →
                s'.data.dmem.get? q = s0.data.dmem.get? q))) s0 := by
  obtain ⟨-, ⟨_, hN, -⟩, -⟩ := Absorb.apre_b h
  exact cXs_to_arriveN (Nd := InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1))) hpa hpq h hC hS hbl hleaf hSl hSc
    hb hHM hS0 (fun _ hq ↦ climbSet_buf hN hq) hRd hWr hrep huptr hA

/-- **From the claimed flag through `complete`'s first `lock xadd`**: `cXs_to_arriveW`, a return with no more said. -/
theorem cXs_to_arrive (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, segRd S m0 st np up ups first xs q → Rd q)
    (hWr : ∀ q, segWr S m0 st np q → Wr q) {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cXs
      (Absorb.PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    let Ret := fun s : MachineState ↦ ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)
    let n := (rowsOf st.leaves.rowBytes xs).length >>> st.cut
    let F := first >>> st.cut
    let L := st.cut + Builder.climbHeight 4 n
    let r := runAbsorb keccakF1600 2 (.node 64 st.cut F n) (Absorb.hashedSt st first xs)
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨ Ret s ∨
      ∃ c : Complete.Call, XaddCall kq Sc S0 m0 st np up ups first xs Ret c s ∧
        (∀ q, Xn m0 st np up ups q → s0.data.dmem.get? q = m0.dmem.get? q) ∧
        (∀ q, HeapAt (merkleHeap (reg m0 .rdi)) s0.data.dmem q → ¬ scratchRet m0 S q) ∧
        AtomicAt Host.exe
          [(unitAddr uptr L ((F >>> Builder.climbHeight 4 n) / min unitNodes (N >>> L)), 8)] s ∧
        step1 Host.exe s fun s' ↦ XAt kq c r.1 r.2 s' ∧ RepMem np uptr N cut d0 s'.data.dmem r.1 ∧
          ∀ q, ¬ scratchRet m0 S q → ¬ InBuilder np uptr N cut q →
            s'.data.dmem.get? q = s0.data.dmem.get? q) s0 := by
  intro Ret n F L r
  refine (cXs_to_arriveW hpa hpq h hC hS hbl hleaf hSl hSc hb hHM hS0 hRd hWr hrep huptr hA).monoR fun s hs ↦ ?_
  rcases hs with hs | ⟨hxn, hh, ⟨hs, -⟩ | ⟨c, hx, hs⟩⟩
  · exact .inl hs
  · exact .inr (.inl hs)
  · exact .inr (.inr ⟨c, hx, hxn, hh, hs⟩)

end

end

#guard_axioms Absorb.cXs_stepR
#guard_axioms eventually_callFrame
#guard_axioms xadd_arrive
#guard_axioms XaddCall.arrive
#guard_axioms cXs_to_xaddN
#guard_axioms cXs_to_xaddW
#guard_axioms cXs_to_xaddRep
#guard_axioms ret_repMem
#guard_axioms cXs_to_arriveN
#guard_axioms cXs_to_arriveW
#guard_axioms cXs_to_arrive

end ProverAsm.Commit.X64.Keep
