module

public import ProverAsm.Commit.X64.Keep.SinkSegs
public import ProverAsm.Commit.X64.Keep.SegClaimRep

/-!
# The first segment of a sink call, the flags allocated

From the sink's entry with the flags' `Once` complete (`OnceDone`) a call of the Merkle sink runs the closure and
`absorb`'s checks to the claim's `lock xchg`, writing only its stack and calling nothing (`to_xchgL`); the `xchg` is an
atomic access to the block's flag, and after it the call stands at `ClaimB`, the model's claim step done
(`SinkWin.Ok.seg0_done`): `SinkWin.Seg0` for that case.

The case left, `SinkWin.Seg0New`, is the one where the flags are not allocated yet: that call goes through
`OnceLock::initialize`, which allocates them. `SinkWin.Ok.seg0_of_new` gives `SinkWin.Seg0` from it.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.SinkRealized
open ProverAsm.Commit.X64.Finish (AtF MineF frame_stack)
open ProverAsm.Commit.X64.Absorb (AbsorbPreW PX PXs PS Xa Xn LiftL leadRd liftL_segIn to_xchgL cX_xchg apre_b
  apre_rt apre_flags xa_off usizeAt_byte)

@[expose] public section

/-! ## `absorb` at its swap and after it -/

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {B : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {done : Nat → Bool} {f : Nat} {xs : List K} {m : MachineData} {g : Nat → BitVec 64}
  {s : MachineState}

/-- **The word the swap writes is the block's flag** of the memory there, whose `Once` is complete. -/
theorem cX_flag {fp : Option (BitVec 64 × Nat)}
    (hA : AtF k m Absorb.fsz σ0 S (Xa m B np up ups fp) Absorb.cX
      (PX rt S σ0 m (Xa m B np up ups fp) (Xn m B np up ups) B fp done f xs) g s) :
    OnceDone (reg m .rdi) s.data.dmem ∧ (g 27).toNat < flagsLen (reg m .rdi) s.data.dmem ∧
      g 29 = flagsPtr (reg m .rdi) s.data.dmem + BitVec.ofNat 64 (g 27).toNat := by
  obtain ⟨⟨-, -, -, hon, -⟩, -, hlt, hu288, hu296, -⟩ := hA.p
  obtain ⟨σ, ⟨f', nf⟩, -, -, ⟨hw, -⟩, -⟩ := hon
  have e1 : flagsPtr (reg m .rdi) s.data.dmem = g 26 := by
    unfold flagsPtr
    rw [show wordOf s.data.dmem (reg m .rdi + BitVec.ofNat 64 mbFlagsPtr) 8 = (g 26).toNat from wordOf_of_usizeAt hu288,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e2 : flagsLen (reg m .rdi) s.data.dmem = (g 24).toNat := wordOf_of_usizeAt hu296
  refine ⟨?_, by rw [e2]; exact hlt, ?_⟩
  · have e := hw.2
    simp only [off, add_ofNat_add] at e
    exact e
  · have hb3 : (Absorb.cX.envAt k g s.data).regions[3]? = some (g 29, 1) := rfl
    have hal := hA.m.aliases (.bin .add .W64 (.var 26) (.var 27)) 3 0 rfl
    rw [Env.base_eq hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal, e1]
    show BinOp.apply .add .W64 (g 26) (g 27) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A byte that `absorb`'s run to right after the swap leaves alone**: mapped, off the runtime's memory, the builder's
buffers, the `OnceLock` and the frame. -/
theorem cXs_keep {fp : Option (BitVec 64 × Nat)} (h : AbsorbPreW rt S lanes σ0 B np up ups fp done f xs m)
    (hS : Absorb.fsz ≤ S)
    (hA : AtF k m Absorb.fsz σ0 S (Xa m B np up ups fp) Absorb.cXs
      (PXs rt S σ0 m (Xa m B np up ups fp) (Xn m B np up ups) B fp done f xs) g s) (q : BitVec 64)
    (hm : (m.dmem.get? q).isSome) (ho : ¬ σ0.own q) (hx : ¬ Xa m B np up ups fp q)
    (hb : ¬ InRange (reg m .rdi + BitVec.ofNat 64 288) 24 q)
    (hs : ¬ ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat)) :
    s.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨hS0, hS1⟩ := Finish.stack_facts (apre_rt h)
  have hreg : (Absorb.cXs.envAt k g s.data).regions =
      [(rspOf m - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8), (reg m .rdi, 328), (gotAddr "memcpy", 8)] :=
    Absorb.rs3_regions hA rfl rfl
  have hpnw : NoWrap (reg m .rdi) 328 := hA.wf.noWrap 1 (reg m .rdi) 328 (by rw [hreg]; rfl)
  unfold NoWrap at hpnw
  refine hA.frame q ?_
  rintro (⟨r, hr, b, sz, hb', h1, h2⟩ | h | (h | h | h) | h)
  · simp only [Absorb.cXs, Absorb.dirtyO, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hreg] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      simp only at h1 h2
      rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
      exact hs ⟨by omega, by omega⟩
    · rw [hreg] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      simp only at h1 h2
      have e : (reg m .rdi + BitVec.ofNat 64 288).toNat = (reg m .rdi).toNat + 288 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact hb ((inRange_iff (by rw [e]; omega)).mpr (by rw [e]; omega))
  · exact h
  · exact ho h
  · have := (inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)).mp h
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at this
    exact hs (by omega)
  · exact hx h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **Memory and the runtime right after the swap**, the flags `fl` allocated at the entry and the block not done: the
flags' bytes are the entry's with the block's set, the return address and every other mapped byte off the stack and the
runtime's memory are the entry's, and the runtime owns nothing new but unmapped memory. -/
theorem claimed_mem {fl : BitVec 64 × Nat} (h : AbsorbPreW rt S lanes σ0 B np up ups (some fl) done f xs m)
    (hS : Absorb.fsz ≤ S)
    (hA : AtF k m Absorb.fsz σ0 S (Xa m B np up ups (some fl)) Absorb.cXs
      (PXs rt S σ0 m (Xa m B np up ups (some fl)) (Xn m B np up ups) B (some fl) done f xs) g s)
    (hnd : done (f >>> (g 25).toNat) = false) :
    ∃ σ, RtAt rt σ s.data.dmem ∧ KeepsLive σ0 σ ∧ (∀ b ∈ σ.live, b ∈ σ0.live) ∧
      (∀ q, σ.own q → σ0.own q ∨ (m.dmem.get? q).isNone) ∧
      (∀ i < fl.2, s.data.dmem.get? (fl.1 + BitVec.ofNat 64 i) =
        some (if done i || i == f >>> (g 25).toNat then 1 else 0)) ∧
      (∀ i < 8, s.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i)) ∧
      ∀ q, (m.dmem.get? q).isSome → ¬ σ0.own q → ¬ scratchRet m S q → ¬ InRange fl.1 fl.2 q →
        s.data.dmem.get? q = m.dmem.get? q := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := Finish.stack_facts hrt
  obtain ⟨-, -, hPS⟩ := hA.p
  obtain ⟨-, -, -, -, -, hon, hxn⟩ := hPS hnd
  obtain ⟨σ, fl', hσ, ⟨hkl, hnl, hpad⟩, hlock, -, hfl, -, hsome, -⟩ := hon
  rw [hsome _ rfl] at hlock hfl
  have hret8 : ∀ i < 8, scratchRet m S (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦
    ret_on_stack m S hi
  have hrn : ∀ i < 8, (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := fun i hi ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  refine ⟨σ, ⟨hσ.1, hσ.2.1, hσ.2.2.1⟩, hkl, fun b hb ↦ (hnl b hb).resolve_right fun h ↦ (nomatch h.1),
    fun q hq ↦ (hσ.2.2.2 q hq).imp_right fun h ↦ h.resolve_right id, fun i hi ↦ (hfl i hi).2.2.2, fun i hi ↦ ?_,
    fun q hm ho hs hf ↦ ?_⟩
  · refine cXs_keep h hS hA _ ?_ (hrt.2.2.2.1 _ (hret8 i hi)) (fun hx ↦ xa_off h hx (hret8 i hi)) (fun hb ↦ ?_)
      (by rw [hrn i hi]; omega)
    · have := hrt.1.2.2 (S + i) (by omega)
      rwa [← add_ofNat_add, BitVec.sub_add_cancel] at this
    · have e := eq_add_of_inRange hb
      have hlt : (rspOf m + BitVec.ofNat 64 i - (reg m .rdi + BitVec.ofNat 64 288)).toNat < 24 := hb
      have hs := hret8 i hi
      rw [e, add_ofNat_add] at hs
      exact (Absorb.p_mine h (by omega)).2.2.1 hs
  by_cases hx : Xa m B np up ups (some fl) q
  · refine hxn q ?_ hm
    obtain ⟨r, hr, hin⟩ := hx
    have : r ∈ (builderRegions (reg m .rdi) np up ups none B).tail ∨ r = fl := by
      simp only [builderRegions, List.cons_append, List.tail_cons, List.mem_cons, List.mem_append,
        Option.toList_none, Option.toList_some, List.not_mem_nil, or_false] at hr ⊢
      tauto
    exact this.elim (fun h ↦ ⟨r, h, hin⟩) fun h ↦ absurd (h ▸ hin) hf
  by_cases hb : InRange (reg m .rdi + BitVec.ofNat 64 288) 24 q
  · -- the `OnceLock`'s words hold what they held
    obtain ⟨hw, hu, hu8, -⟩ := hlock
    obtain ⟨hw', hu', hu8', -⟩ := (apre_b h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [off] at hw hu hu8 hw' hu' hu8'
    rw [add_ofNat_add] at hw hu8
    have e := eq_add_of_inRange hb
    have hlt : (q - (reg m .rdi + BitVec.ofNat 64 288)).toNat < 24 := hb
    generalize (q - (reg m .rdi + BitVec.ofNat 64 288)).toNat = j at e hlt
    subst e
    rw [add_ofNat_add]
    by_cases h8 : j < 8
    · rw [← add_ofNat_add, usizeAt_byte hu h8, usizeAt_byte hu' h8]
    by_cases h16 : j < 16
    · obtain ⟨j', rfl⟩ : ∃ j', j = 8 + j' := ⟨j - 8, by omega⟩
      rw [show 288 + (8 + j') = 296 + j' by omega, ← add_ofNat_add, usizeAt_byte hu8 (by omega),
        usizeAt_byte hu8' (by omega)]
    by_cases h20 : j < 20
    · obtain ⟨j', rfl⟩ : ∃ j', j = 16 + j' := ⟨j - 16, by omega⟩
      rw [show 288 + (16 + j') = 304 + j' by omega, ← add_ofNat_add, hw.get? (by omega), hw'.get? (by omega)]
    · exact hpad _ (by omega) (by omega)
  · refine cXs_keep h hS hA q hm ho hx hb fun h1 ↦ hs ?_
    unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega

/-- **`XchgRun` from `absorb`'s cut right after the swap**, anchored at the memory `d0` of the sink call's entry, the
return address and `absorb`'s precondition there. -/
theorem xchgRun_of {ka : Nat} (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m0 m1 : MachineData}
    {B0 : Builder} {np0 up0 : BitVec 64} {ups0 : List (BitVec 64)} {fp0 : Option (BitVec 64 × Nat)} {done0 : Nat → Bool}
    {σe : RtState} {Out : BitVec 64 → Prop} {Hc : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {Q : (Nat → BitVec 64) → Prop}
    (ht : Sink.Tail m0 { m1 with dmem := m0.dmem })
    (hpre : AbsorbPreW rt S lanes σe B0 np0 up0 ups0 fp0 done0 f xs { m1 with dmem := m0.dmem }) (hS : Absorb.fsz ≤ S)
    (hA : At2 ka m1 Absorb.fsz Out Hc Absorb.cXs P g s) (hdf : s.data.df = false) (hk : Kept m0.dmem s.data.dmem)
    (hret : word m0.dmem (rspOf m1) = word m1.dmem (rspOf m1)) (hQ : Q g) : XchgRun rt S Q m0 s := by
  have hreg : ∀ r, (Absorb.cXs.regions g)[r]? = (Absorb.rs3[r]?).map fun p : Nat × Nat => (g p.1, p.2) :=
    Cut.regions_get _ _
  have hA2 := At2.reanchorAt hA cXs_memFree (dA := m0.dmem) (d' := s.data.dmem) (H' := fun _ _ => True)
    (P' := fun _ d => d.df = false)
    (Out' := fun a => ¬ (InRange (g 17) (Absorb.fsz + 8) a ∨ InRange (g 5) 328 a ∨ InRange (g 18) 8 a))
    (fun _ h => h) hk (fun a ha => absurd (.inl trivial) ha) (fun w hw i hi => rfl) (hret.trans hA.fixed.ret.symm)
    (fun r b n hb _ i hi => ?_) (fun r hr => by simp [Absorb.cXs] at hr) hdf
  · exact ⟨{ m1 with dmem := m0.dmem }, ka, _, _, _, _, _, _, _, _, _, _, _, _, g, hpa, ht, hpre, hS, hA2, hQ⟩
  · rw [hreg] at hb
    match r, hb with
    | 0, hb =>
      simp only [Absorb.rs3, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inl (Runtime.inRange_add hi))
    | 1, hb =>
      simp only [Absorb.rs3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inr (.inl (Runtime.inRange_add hi)))
    | 2, hb =>
      simp only [Absorb.rs3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inr (.inr (Runtime.inRange_add hi)))
    | r + 3, hb => simp [Absorb.rs3] at hb

/-- **The `RtLink` of the claim's `xchg`**, the heap as before and its one changed block `fl`. -/
theorem claimed_link {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {m0 : MachineData}
    {M M' : DataMem} {σ₀ σ : RtState} {fl : BitVec 64 × Nat} (hrt : RtAt rt σ M') (hHl : ∀ b ∈ H M', b ∈ σ.live)
    (hk : Kept M M') (hkl : KeepsLive σ₀ σ) (hown : ∀ q, σ.own q → σ₀.own q ∨ (M.get? q).isNone)
    (hnl : ∀ b ∈ σ.live, b ∈ σ₀.live) (hH : H M' = H M) (hfl : fl ∈ H M)
    (hsm : ∀ q, (M.get? q).isSome → ¬ σ₀.own q → ¬ scratchRet m0 S q → ¬ InRange fl.1 fl.2 q →
      M'.get? q = M.get? q) : RtLink rt S J H m0 σ₀ σ M M' where
  rtAt := hrt
  live := hHl
  kept := hk
  keeps := hkl
  own := hown
  born b hb hb' := absurd (hnl b hb) hb'
  old b hb := .inl (by rwa [hH] at hb)
  mono b hb := by rwa [hH]
  same q hq := by
    obtain ⟨-, h2⟩ := not_or.mp hq
    obtain ⟨h2, h3⟩ := not_or.mp h2
    obtain ⟨h3, h4⟩ := not_or.mp h3
    obtain ⟨h4, h5⟩ := not_or.mp h4
    refine hsm q ?_ h4 h2 fun h ↦ h3 ⟨fl, by rw [hH]; exact hfl, h⟩
    rwa [← Option.not_isNone, Bool.not_eq_true', ← Bool.not_eq_true]

end

/-! ## The window -/

namespace SinkWin

/-- **What the first segment needs of the window beyond `SinkWin.Ok` and `SinkWin.Env`**: the closure and `absorb`
placed, the closure the sink's entry, its environment's word among the window's tables, and the job's bytes mapped in
memory that represents the model. -/
structure Env0 [Host] (W : SinkWin) : Prop where
  closure : ∃ kc, Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc ∧
    Kraken.Labels.label! Sink.closureLabel = Host.addrOf kc
  absorb : ∃ ka, Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka ∧
    Kraken.Labels.label! absorbLabel = Host.addrOf ka
  entry : W.sink.entry = Kraken.Labels.label! Sink.closureLabel
  envTab : ∃ bs : List UInt8, bs.length = 8 ∧ (W.sink.data, bs) ∈ W.tabs
  mapped : ∀ M s, W.Rep M s → ∀ q, W.J q → (M.get? q).isSome

section
variable [Host] {W : SinkWin} {sb : List UInt8} {ups : List (BitVec 64)} {kq Sl Sh Sm Sc S0 : Nat}

/-- `absorb`'s frame fits the call's stack. -/
theorem stack_le (hE : W.Env sb ups kq Sl Sh Sm Sc S0) : Absorb.fsz ≤ W.S := by
  have := hE.memStack
  omega

/-- **`absorb`'s precondition** at the closure's tail jump, from the call's and the representation at one memory. -/
theorem Ok.apre (h : W.Ok) (hE : W.Env sb ups kq Sl Sh Sm Sc S0) {i : Nat} (hN : W.row i ≤ W.N)
    {m0 m1 : MachineData} {σ : RtState}
    {M : DataMem} {s : St} (hc : W.CallAt i m0 σ M) (hR : W.Rep M s) (ht : Sink.Tail { m0 with dmem := M } m1) :
    ∃ d0 x, MerkleInst.Rep W.cx W.p W.np W.uptr W.N W.cut d0 W.Arena W.Free W.first0 s x ∧
      MerkleInst.Rep W.cx W.p W.np W.uptr W.N W.cut M W.Arena W.Free W.first0 (M, s.2) x ∧
      AbsorbPreW W.rt W.S W.cx.sh.lanes σ x.1 W.np W.units ups (flagsOf W.p M) (flagsDone W.p M) (W.row i)
        (W.blkR (W.row i)) m1 := by
  have hJh : ∀ q, Hdr W.p q ∨ InBuilder W.np W.uptr W.N W.cut q ∨ MerkleRead W.p W.units W.N W.tabs q → W.J q :=
    fun q hq ↦ hq.elim (h.hdr q) fun hq ↦ hq.elim h.builder (h.read q)
  have hH : ∀ d, OnceDone W.p d → (flagsPtr W.p d, flagsLen W.p d) ∈ W.H d := fun d ↦ mem_merkleHeap
  obtain ⟨-, d0, x, hR0, -, -⟩ := id hR.1
  have hRM : MerkleInst.Rep W.cx W.p W.np W.uptr W.N W.cut M W.Arena W.Free W.first0 (M, s.2) x :=
    sinkRep_rep h.layout h.free (fun q hq ↦ hJh q (hq.elim .inl (.inr ∘ .inl))) hH W.heap_hdr hR hR0
  obtain ⟨B0, Cc, Bb, φ, hrun⟩ := hR0.2.2.2.2.2
  have hI := merkleInv_subset hE.tabs (sinkRep_merkle h.layout h.free hJh hH W.heap_hdr hR).1
  have hlen : (W.blkR (W.row i)).length = 2 ^ W.cx.sh.b * W.aT.numNtts := by simp [blockRows]
  have hrdi : reg m0 .rdi = W.sink.data := hc.1.2.1
  exact ⟨d0, x, hR0, hRM, apreW_of_call (sb := sb) (m := { m0 with dmem := M }) hc.1 ht
    (by rw [ht.2.2.1]; show word M (reg m0 .rdi) = W.p; rw [hrdi]; exact h.env M s hR) h.layout hI hRM hE.lh hE.leaf
    hE.slot (hE.vtable _) hE.align hE.len hE.uptr
    (fun j u _ ↦ Nat.lt_of_le_of_lt (units_le_of_inv hrun.inv j u) (by decide))
    (fun q hq ↦ h.own q (hq.imp_right (merkleOwn_tabs hE.tabs))) hE.nodes (hH _) hN
    (by rw [hlen]; exact Nat.mul_pos (Nat.two_pow_pos _) hE.words) (by rw [hlen]; exact hE.words63)⟩

omit [Host] in
/-- **A block that is ready in the model's state is ready in memory** that represents it: it fits, and it is not done;
and the model's claim does not skip it. -/
theorem Ok.ready_mem (h : W.Ok) {i : Nat} {M : DataMem} {s : St} (hR : W.Rep M s)
    (hI : MerkleInv W.p W.np W.units W.uptr W.N W.cut W.lh W.tabs W.Arena W.Free M) {d0 : DataMem} {x : MerkleConf}
    (hR0 : MerkleInst.Rep W.cx W.p W.np W.uptr W.N W.cut d0 W.Arena W.Free W.first0 s x)
    (hRM : MerkleInst.Rep W.cx W.p W.np W.uptr W.N W.cut M W.Arena W.Free W.first0 (M, s.2) x)
    (hG : W.first0 + i < W.cx.G0)
    (hr : BlockReady W.job W.cx.sh.b (W.row i) (W.blkR (W.row i)) s.1) :
    MerkleFits W.p W.cx.sh.b (W.row i) (W.blkR (W.row i)).length M ∧ ¬ MerkleDone W.p M (W.row i) ∧
      ¬ Skip W.cx W.p W.Arena s.1 (W.first0 + i) := by
  obtain ⟨e, ls⟩ := s
  have hrow : W.row i / 2 ^ W.cx.sh.b = W.first0 + i := by
    show (W.aT.firstRow + i * 2 ^ W.cx.sh.b) / _ = _
    rw [h.first, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hi : MerkleInv W.p W.np W.units W.uptr W.N W.cut W.lh W.tabs W.Arena W.Free e := hR.1.1
  have hlv := (inv_leaves hI).trans h.leaves
  have hx : AtStart (x.2 (W.first0 + i)) := by
    by_contra hx
    exact hr.1 ((merkleDone_iff_at h.layout hR0 ((inv_leaves hi).trans h.leaves) _).mpr ⟨by rw [hrow]; exact hG,
      by rw [hrow]; exact hx⟩)
  refine ⟨?_, fun hd ↦ ?_, ?_⟩
  · obtain ⟨a1, a2, a3, -, a5⟩ := (hr.2.1 : MerkleFits W.p W.cx.sh.b _ _ e)
    refine ⟨?_, a2, ?_, fun ho ↦ ?_, ?_⟩
    · rw [inv_rows hI]; rwa [inv_rows hi] at a1
    · rw [inv_leaves hI]; rwa [inv_leaves hi] at a3
    · have hlen : flagsLen W.p M = W.cx.G0 := (len_word h.layout.hdr hRM ((onceDone_iff h.layout.hdr hRM).mp ho)).2
      rw [hlen, hlv, ← G0_mul W.cx, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · rw [inv_cut hI]; rwa [inv_cut hi] at a5
  · have := ((merkleDone_iff_at h.layout hRM hlv _).mp hd).2
    rw [hrow] at this
    exact this hx
  · rintro (hG' | ⟨ho, hf | hf⟩)
    · omega
    · obtain ⟨-, -, hfl⟩ := hR0.2.2.2.1 ho
      have hlen : flagsLen W.p e = W.cx.G0 := (len_word h.layout.hdr hR0 ((onceDone_iff h.layout.hdr hR0).mp ho)).2
      refine hf ?_
      unfold flagByte
      rw [show e.get? _ = _ from hfl (W.first0 + i) (by show _ < flagsLen W.p e; rw [hlen]; exact hG)]
      simp [OutFlags, hx]
    · obtain ⟨h1, h2, -⟩ := hR0.2.2.2.1 ho
      exact hf ⟨⟨h1, h2⟩, (len_word h.layout.hdr hR0 ((onceDone_iff h.layout.hdr hR0).mp ho)).2⟩


/-- **The claim's `xchg` against the call and the model**: from memory `M`, whose flags are allocated, to `M'`, which is
`M` but for the block's flag set (`hfl`), the stack and the runtime's memory (`hsm`), the runtime from `σ₀` to `σ`
owning nothing new but unmapped memory: the call's precondition and the representation after the model's claim hold at
`M'`, and the segment is an `RtLink`. -/
theorem Ok.claimed_call (h : W.Ok) (hmap : ∀ M s, W.Rep M s → ∀ q, W.J q → (M.get? q).isSome) {c : Claim} {i : Nat}
    {m0 : MachineData} {M M' : DataMem} {s : St} {σ₀ σ : RtState} (hG : W.first0 + i < W.cx.G0)
    (hcl : ClaimOf W.T W.wt c) (hi1 : c.start ≤ i) (hi2 : i < c.stop) (hc : W.CallAt i m0 σ₀ M) (hR : W.Rep M s)
    (hn : s.2 c (W.first0 + i) = none) (ho : OnceDone W.p M) {x : MerkleConf}
    (hRM : MerkleInst.Rep W.cx W.p W.np W.uptr W.N W.cut M W.Arena W.Free W.first0 (M, s.2) x)
    (hns : ¬ Skip W.cx W.p W.Arena s.1 (W.first0 + i)) (hrt : RtAt W.rt σ M') (hkl : KeepsLive σ₀ σ)
    (hnl : ∀ b ∈ σ.live, b ∈ σ₀.live) (hown : ∀ q, σ.own q → σ₀.own q ∨ (M.get? q).isNone) (hk : Kept M M')
    (hfl0 : ∀ k < flagsLen W.p M, M.get? (flagsPtr W.p M + BitVec.ofNat 64 k) =
      some (if flagsDone W.p M k then 1 else 0))
    (hfl : ∀ k < flagsLen W.p M, M'.get? (flagsPtr W.p M + BitVec.ofNat 64 k) =
      some (if flagsDone W.p M k || k == W.first0 + i then 1 else 0))
    (hsm : ∀ q, (M.get? q).isSome → ¬ σ₀.own q → ¬ scratchRet m0 W.S q →
      ¬ InRange (flagsPtr W.p M) (flagsLen W.p M) q → M'.get? q = M.get? q) :
    W.CallAt i m0 σ M' ∧ W.Rep M' (liftStep c (W.step c (W.first0 + i)) s) ∧
      RtLink W.rt W.S W.J W.H m0 σ₀ σ M M' ∧ ∀ q, W.J q → M'.get? q = M.get? q := by
  obtain ⟨hrt0, -, -, -, -, -, -, hsJ, hJo, hHl, hoff, hro, -, hrJ, hrH, hHS⟩ := id hc.1
  have hJm := hmap M s hR
  -- the flags are bytes of `Arena`, mapped, and the call's rows, stack and the job's bytes off them
  have hflA : ∀ q, InRange (flagsPtr W.p M) (flagsLen W.p M) q → W.Arena q := fun q hq ↦
    arena_of_flagsBlk hRM ⟨ho, hq⟩
  have hflH : (flagsPtr W.p M, flagsLen W.p M) ∈ W.H M := mem_merkleHeap ho
  have hG0 : flagsLen W.p M = W.cx.G0 := (len_word h.layout.hdr hRM ((onceDone_iff h.layout.hdr hRM).mp ho)).2
  have hJk : ∀ q, W.J q → M'.get? q = M.get? q := fun q hq ↦
    hsm q (hJm q hq) (hJo q hq).1 (fun hs ↦ hsJ q hs hq) fun hf ↦ h.arena q hq (hflA q hf)
  have hrowS : ∀ q, InRange (reg m0 .rdx) (8 * (W.blkR (W.row i)).length) q → (M.get? q).isSome ∧
      ¬ σ₀.own q := fun q hq ↦ CallAtM.sets_off hc hJm (.inr (.inr (.inl hq)))
  have hstS : ∀ q, scratchRet m0 W.S q → (M.get? q).isSome := fun q hq ↦
    (CallAtM.sets_off hc hJm (.inr (.inl hq))).1
  have hrows : ∀ q, InRange (reg m0 .rdx) (8 * (W.blkR (W.row i)).length) q → M'.get? q = M.get? q := fun q hq ↦ by
    refine hsm q (hrowS q hq).1 (hrowS q hq).2
      (fun hs ↦ Absorb.off_not_scratch hrt0 hoff hq hs) fun hf ↦ ?_
    have e := eq_add_of_inRange hq
    rw [e] at hf
    exact hrH _ hq _ hflH hf
  have hHeq : W.H M' = W.H M := W.heap_hdr M M' fun q hq ↦ hJk q (h.hdr q hq)
  have hown' : ∀ q, σ.own q → σ₀.own q ∨ ¬ (scratchRet m0 W.S q ∨
      InRange (reg m0 .rdx) (8 * (W.blkR (W.row i)).length) q ∨ JobByte W.J W.H M q) := fun q hq ↦ by
    refine (hown q hq).imp_right fun hu hq ↦ ?_
    have : (M.get? q).isSome := by
      rcases hq with hq | hq | hq | ⟨b, hb, hin⟩
      · exact hstS q hq
      · exact (hrowS q hq).1
      · exact hJm q hq
      · obtain ⟨-, rfl⟩ := mem_merkleHeap_iff.mp hb
        rw [eq_add_of_inRange hin, hfl0 _ hin]; rfl
    rw [Option.isNone_iff_eq_none.mp hu] at this; cases this
  have hHl' : ∀ b ∈ W.H M', b ∈ σ.live := fun b hb ↦ hkl b (hHl b (by rwa [hHeq] at hb))
  have hcall' : W.CallAt i m0 σ M' := by
    refine ⟨SinkCallAt.drift hc.1 hk hrows hrt hHl' hown' fun b hb ↦ .inl (by rwa [hHeq] at hb), fun q hq ↦ ?_⟩
    rcases hq with hq | hq | ⟨j, hj, -⟩
    · exact hc.2 q ((hown q hq).imp_right .inl)
    · refine hc.2 q (.inr (.inl ?_))
      cases e : M.get? q with
      | none => rfl
      | some v => have := hk q (by rw [e]; rfl); rw [Option.isNone_iff_eq_none.mp hq] at this; cases this
    · exact absurd hj (Nat.not_lt_zero _)
  -- memory represents the model's state after its claim
  have ht : W.first0 + i ∈ Ctx.claimBlocks W.first0 c :=
    List.mem_map.mpr ⟨i, by rw [claimTasks, List.mem_range'_1]; omega, rfl⟩
  have hrep' : W.Rep M' (liftStep c (W.step c (W.first0 + i)) s) := by
    refine claim_rep h.layout h.place h.pos h.dvd hcl.2.1 ht h.hdr (fun d ↦ mem_merkleHeap)
      (fun d b hb ↦ (mem_merkleHeap_iff.mp hb).2) hR hn hns h.place hk fun q hq ↦ ?_
    unfold claimMem
    rw [ite_eq_left ho, setFlag_get]
    split
    · rename_i h1
      have e : q = flagsPtr W.p M + BitVec.ofNat 64 (W.first0 + i) := by
        have := eq_add_of_inRange (show InRange _ 1 q from h1)
        rwa [show (q - (flagsPtr W.p M + BitVec.ofNat 64 (W.first0 + i))).toNat = 0 by omega,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      rw [e, hfl _ (by rw [hG0]; exact hG)]
      simp
    · rename_i h1
      rcases hq with hq | ⟨b, hb, hin⟩
      · exact hJk q hq
      · rw [show merkleHeap W.p M' = W.H M from hHeq] at hb
        obtain ⟨-, rfl⟩ := mem_merkleHeap_iff.mp hb
        have e := eq_add_of_inRange hin
        have hlt : (q - flagsPtr W.p M).toNat < flagsLen W.p M := hin
        generalize (q - flagsPtr W.p M).toNat = k at e hlt
        subst e
        have hne : k ≠ W.first0 + i := by
          rintro rfl
          exact h1 (by rw [BitVec.sub_self]; decide)
        rw [hfl k hlt, hfl0 k hlt]
        simp [hne]
  exact ⟨hcall', hrep', claimed_link hrt hHl' hk hkl hown hnl hHeq hflH hsm, hJk⟩

/-- **After the swap the call stands at `ClaimB`**, the model's claim step done, with the runtime and memory as `RtLink`
allows: `claimed_mem` against the call's precondition, the representation (`claim_rep`) and the entry. -/
theorem Ok.claimed (h : W.Ok) (hE : W.Env sb ups kq Sl Sh Sm Sc S0) (hZ : W.Env0) {ka : Nat}
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {c : Claim} {i : Nat} {m0 m1 : MachineData}
    {M : DataMem} {s : St} {σ₀ : RtState} (hG : W.first0 + i < W.cx.G0) (hN : W.row i ≤ W.N) (hcl : ClaimOf W.T W.wt c)
    (hi1 : c.start ≤ i) (hi2 : i < c.stop) (hc : W.CallAt i m0 σ₀ M) (hR : W.Rep M s)
    (hlater : ∀ t, W.first0 + i < t → s.2 c t = none) (hn : s.2 c (W.first0 + i) = none)
    (hp : word m0.dmem (reg m0 .rdi) = W.p) {σe : RtState} {se : St} (hcE : W.CallAt i m0 σe m0.dmem)
    (hRE : W.Rep m0.dmem se) (hkE : Kept m0.dmem M) (hsame : ∀ q, W.EntryB m0 q → M.get? q = m0.dmem.get? q)
    (ho : OnceDone W.p M) (ht' : Sink.Tail { m0 with dmem := M } m1) {d0 : DataMem} {x : MerkleConf}
    (hR0 : MerkleInst.Rep W.cx W.p W.np W.uptr W.N W.cut d0 W.Arena W.Free W.first0 s x)
    (hRM : MerkleInst.Rep W.cx W.p W.np W.uptr W.N W.cut M W.Arena W.Free W.first0 (M, s.2) x)
    (hpre : AbsorbPreW W.rt W.S W.cx.sh.lanes σ₀ x.1 W.np W.units ups (some (flagsPtr W.p M, flagsLen W.p M))
      (flagsDone W.p M) (W.row i) (W.blkR (W.row i)) m1)
    (hfit : MerkleFits W.p W.cx.sh.b (W.row i) (W.blkR (W.row i)).length M) (hnd : ¬ MerkleDone W.p M (W.row i))
    (hns : ¬ Skip W.cx W.p W.Arena s.1 (W.first0 + i)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF ka m1 Absorb.fsz σ₀ W.S (Xa m1 x.1 W.np W.units ups (some (flagsPtr W.p M, flagsLen W.p M))) Absorb.cXs
      (PXs W.rt W.S σ₀ m1 (Xa m1 x.1 W.np W.units ups (some (flagsPtr W.p M, flagsLen W.p M)))
        (Xn m1 x.1 W.np W.units ups) x.1 (some (flagsPtr W.p M, flagsLen W.p M)) (flagsDone W.p M) (W.row i)
        (W.blkR (W.row i))) g st)
    (h25 : (g 25).toNat = W.cx.sh.b) :
    ClaimB W.rt W.S W.sink W.J W.H W.job (W.row i) (W.blkR (W.row i)) W.Rep W.cx W.N W.cut W.lh c (W.first0 + i) m0 st
        (liftStep c (W.step c (W.first0 + i)) s) ∧
      ∃ σ₁, RtLink W.rt W.S W.J W.H m0 σ₀ σ₁ M st.data.dmem := by
  have hm1 : m1.dmem = M := ht'.1
  have hrsp : rspOf m1 = rspOf m0 := Sink.rspOf_tail (m := { m0 with dmem := M }) ht'
  have hstk1 : ∀ q, scratchRet m1 W.S q ↔ scratchRet m0 W.S q := fun q ↦ by unfold scratchRet; rw [hrsp]
  have hrdi : reg m1 .rdi = W.p := by
    rw [ht'.2.2.1]; show word M (reg m0 .rdi) = W.p; rw [hc.1.2.1]; exact h.env M s hR
  -- the block's index
  have hrow : W.row i = (W.first0 + i) * 2 ^ W.cx.sh.b := by
    show W.aT.firstRow + i * 2 ^ W.cx.sh.b = _
    rw [h.first, ← Nat.add_mul]
  have hfit1 : MerkleFits (reg m1 .rdi) W.cx.sh.b (W.row i) (W.blkR (W.row i)).length m1.dmem := by
    rw [hrdi, hm1]; exact hfit
  have hnd1 : ¬ MerkleDone (reg m1 .rdi) m1.dmem (W.row i) := by rw [hrdi, hm1]; exact hnd
  have hdb := Absorb.done_of_fits hpre hfit1 hnd1
  have hidx : W.row i >>> (g 25).toNat = W.first0 + i := by
    rw [h25, hrow, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hdb' : flagsDone W.p M (W.row i >>> (g 25).toNat) = false := by rw [h25]; exact hdb
  obtain ⟨σ, hrt, hkl, hnl, hown, hfl, hret, hsm⟩ := claimed_mem hpre (stack_le hE) hA hdb'
  rw [hm1] at hown hret hsm
  rw [hrsp] at hret
  rw [hidx] at hfl
  dsimp only at hfl hsm
  have hk : Kept M st.data.dmem := by rw [← hm1]; exact hA.kept
  generalize hM' : st.data.dmem = M' at hrt hfl hret hsm hk ⊢
  have hfl0 : ∀ k < flagsLen W.p M, M.get? (flagsPtr W.p M + BitVec.ofNat 64 k) =
      some (if flagsDone W.p M k then 1 else 0) := by
    obtain ⟨-, b, -, -, hby, -⟩ := Absorb.apre_flags hpre
    rw [hm1] at hby
    exact hby
  obtain ⟨hcall', hrep', hlink, hJk⟩ := h.claimed_call hZ.mapped hG hcl hi1 hi2 hc hR hn ho hRM hns hrt hkl hnl hown hk
    hfl0 hfl (fun q h1 h2 h3 h4 ↦ hsm q h1 h2 (fun hs ↦ h3 ((hstk1 q).mp hs)) h4)
  obtain ⟨hrt0, -, -, -, -, -, -, hsJ, -⟩ := id hc.1
  obtain ⟨hlow, hcg⟩ := claimG_of_pxs hA.p hdb'
  have hst2 : (liftStep c (W.step c (W.first0 + i)) s).2 c =
      setAt (s.2 c) (W.first0 + i) (some (.claimed ((W.first0 + i) * 2 ^ W.cx.sh.b) (W.cx.rows (W.first0 + i)))) := by
    show (if c = c then (W.step c (W.first0 + i) (s.1, s.2 c)).2 else s.2 c) = _
    rw [ite_eq_left rfl, show W.step c (W.first0 + i) (s.1, s.2 c) = _ from cstep_claim hn hns]
  obtain ⟨hxN, hxc, hxl⟩ : x.1.numLeaves = W.N ∧ x.1.cut = W.cut ∧ x.1.leaves = W.lh := by
    obtain ⟨B0, Cc, Bb, φ, hrun⟩ := hR0.2.2.2.2.2
    exact ⟨hR0.1.numLeaves_eq, hR0.1.cut_eq, hrun.inv.leaves.trans hE.lh⟩
  have hcg' := hcg
  rw [hxN, hxc, hxl] at hcg'
  have hhdrk : ∀ q, W.EntryB m0 q → (scratchRet m0 W.S q → InRange (rspOf m0) 8 q) →
      M'.get? q = m0.dmem.get? q := fun q hq hr ↦ by
    refine Eq.trans ?_ (hsame q hq)
    rcases hq with hq | ⟨j, hj, -, rfl⟩ | hq
    · have := hr hq
      rw [eq_add_of_inRange this]; exact hret _ this
    · exact hJk _ (h.hdr _ ⟨j, hj, rfl⟩)
    · exact got_of_rtAt ⟨hrt0.2.1, hrt0.2.2.1, hrt0.2.2.2.2.1⟩ hrt hq
  refine ⟨⟨⟨σ, by rw [hM']; exact hcall'⟩, by rw [hM']; exact hrep', fun t' ht' ↦ ?_, ?_, ?_, ?_⟩, σ, ?_⟩
  · rw [hst2]; simp [setAt, show t' ≠ W.first0 + i by omega, hlater t' ht']
  · rw [hst2]; simp [setAt]
  · -- the run, against the entry's memory
    have ht0 : Sink.Tail m0 { m1 with dmem := m0.dmem } := ⟨rfl, ht'.2.1, by
      show reg m1 .rdi = word m0.dmem (reg m0 .rdi)
      rw [hrdi, hp], ht'.2.2.2⟩
    obtain ⟨d0', x', -, -, hpre0⟩ := h.apre hE hN hcE hRE (m1 := { m1 with dmem := m0.dmem }) ht0
    refine xchgRun_of hpa ht0 hpre0 (stack_le hE) hA (hA.p.2.2 hdb').2.2.1
      (fun q hq ↦ by rw [hM']; exact hk q (hkE q hq)) ?_ ⟨hlow, hcg'⟩
    rw [hrsp, hm1]
    unfold word
    rw [loadInt_congr fun i hi => ?_]
    exact (hsame _ (.inl (ret_on_stack m0 W.S hi))).symm
  · intro q hq
    rw [hM']
    rcases hq with hq | ⟨hq, hO⟩ | hq
    · refine hhdrk q (.inl ?_) fun _ ↦ hq
      rw [eq_add_of_inRange hq]; exact ret_on_stack m0 W.S hq
    · rw [hp] at hq hO
      have hnw : NoWrap W.p mbBytes := hR.1.1.2.2.2.2.1 (W.p, mbBytes) (by simp [merkleRegions])
      have hr := (inRange_iff hnw).mp hq
      have e : (q - W.p).toNat = q.toNat - W.p.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hr.1)
      refine hhdrk q (.inr (.inl ⟨_, hq, fun hO' ↦ hO ?_, eq_add_of_inRange hq⟩)) fun hs ↦
        absurd (h.hdr q ⟨_, hq, eq_add_of_inRange hq⟩) (hsJ q hs)
      simp only [mbFlagsPtr, mbOnce] at hO'
      unfold Absorb.OnceB
      omega
    · refine hhdrk q (.inr (.inr hq)) fun hs ↦ ?_
      rw [eq_add_of_inRange hq] at hs
      exact absurd hs (hrt0.2.2.2.2.2 "memcpy" (by simp [runtimeSyms]) _ hq)
  · exact hlink

/-- **The first segment, the flags allocated**: from the sink's entry with their `Once` complete, a call of block `i`
runs within its sets to the claim's `lock xchg`, writing only its stack, and after it stands at `ClaimB`, with the
runtime and memory as `RtLink` allows. `Case` is any family of boundaries that `ClaimB` gives at `1`. -/
theorem Ok.seg0_done (h : W.Ok) (hE : W.Env sb ups kq Sl Sh Sm Sc S0) (hZ : W.Env0)
    {Case : Claim → Nat → MachineData → Nat → MachineState → St → Prop}
    (hCase : ∀ c i m0 st s, ClaimB W.rt W.S W.sink W.J W.H W.job (W.row i) (W.blkR (W.row i)) W.Rep W.cx W.N W.cut W.lh
      c (W.first0 + i) m0 st s → Case c i m0 1 st s)
    {c : Claim} {i : Nat} {m0 : MachineData} {st : MachineState} {s : St} {σ₀ : RtState} (hAt : W.At Case c i m0 0 st s)
    (hc : W.CallAt i m0 σ₀ st.data.dmem) (ho : OnceDone W.p st.data.dmem) :
    W.SegOk Host.exe Case c i m0 0 st s fun st₂ ↦
      ∃ σ₁, RtLink W.rt W.S W.J W.H m0 σ₀ σ₁ st.data.dmem st₂.data.dmem := by
  obtain ⟨hC, hB⟩ := hAt
  rw [ite_eq_left rfl] at hB
  obtain ⟨he, hn, hready, ⟨σe, se, hcE, hRE⟩, hkE, hsame⟩ := hB
  obtain ⟨⟨hcl, hi1, hi2⟩, hp, hstk, -, hR, hlater⟩ := id hC
  obtain ⟨M, hM⟩ : ∃ M, st.data.dmem = M := ⟨_, rfl⟩
  rw [hM] at he hc ho hkE hsame hR
  subst he
  have hG : W.first0 + i < W.cx.G0 := by have := hcl.2.1; have := hE.fit; omega
  have hrow : W.row i = (W.first0 + i) * 2 ^ W.cx.sh.b := by
    show W.aT.firstRow + i * 2 ^ W.cx.sh.b = _
    rw [h.first, ← Nat.add_mul]
  have hN : W.row i ≤ W.N := by
    rw [hrow, h.leaves, ← G0_mul W.cx]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt hG)
  obtain ⟨⟨kc, hpc, hkc⟩, ka, hpa, hka⟩ := And.intro hZ.closure hZ.absorb
  have hrdi : reg m0 .rdi = W.sink.data := hc.1.2.1
  obtain ⟨hrt0, -⟩ := id hc.1
  obtain ⟨bs, hbl, hbs⟩ := hZ.envTab
  have hI := (sinkRep_merkle h.layout h.free
    (fun q hq ↦ hq.elim (h.hdr q) fun hq ↦ hq.elim h.builder (h.read q)) (fun d ↦ mem_merkleHeap) W.heap_hdr hR).1
  have henvR : ∀ j < 8, InRange W.sink.data bs.length (W.sink.data + BitVec.ofNat 64 j) := fun j hj ↦
    Runtime.inRange_add (by rw [hbl]; exact hj)
  have hdnw : NoWrap W.sink.data 8 := by
    have := hI.2.2.2.2.1 (W.sink.data, bs.length)
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, hbs, rfl⟩))
    rwa [hbl] at this
  have hdm : Mapped M W.sink.data 8 := fun j hj ↦
    (hI.1 _ (.inr (.inr (.inr (.inr ⟨_, hbs, henvR j hj⟩))))).2.2.2
  have hrm : Mapped M (rspOf m0) 8 := fun j hj ↦
    (CallAtM.sets_off hc (hZ.mapped M s hR) (.inr (.inl (ret_on_stack m0 W.S hj)))).1
  have hrnw : NoWrap (rspOf m0) 8 := hrt0.1.2.1
  show Eventually _ _ (⟨{ m0 with dmem := M }, W.sink.entry⟩ : MachineState)
  rw [hZ.entry]
  refine (Sink.closure_tailIn (m := { m0 with dmem := M }) hpc hkc hrm hrnw
    (by show Mapped M (reg m0 .rdi) 8; rw [hrdi]; exact hdm)
    (by show NoWrap (reg m0 .rdi) 8; rw [hrdi]; exact hdnw) fun j hj ↦
      ⟨.inl (.inl (ret_on_stack m0 W.S hj)),
        .inr (.inr (.inr (.inr (.inl ⟨_, hbs, by
          show InRange _ _ (reg m0 .rdi + _); rw [hrdi]; exact henvR j hj⟩))))⟩).bindR fun s₁ ⟨hpc1, ht⟩ ↦ ?_
  obtain ⟨m1, pc1⟩ := s₁
  dsimp only at hpc1 ht
  subst hpc1
  have hm1 : m1.dmem = M := ht.1
  have hrsp : rspOf m1 = rspOf m0 := Sink.rspOf_tail (m := { m0 with dmem := M }) ht
  have hstk1 : ∀ q, scratchRet m1 W.S q → scratchRet m0 W.S q := fun q ↦ by unfold scratchRet; rw [hrsp]; exact id
  have hrdi1 : reg m1 .rdi = W.p := by
    rw [ht.2.2.1]; show word M (reg m0 .rdi) = W.p; rw [hrdi]; exact h.env M s hR
  obtain ⟨d0, x, hR0, hRM, hpre⟩ := h.apre hE hN hc hR ht
  obtain ⟨hfit, hnd, hns⟩ := h.ready_mem hR hI hR0 hRM hG hready
  rw [show flagsOf W.p M = some (flagsPtr W.p M, flagsLen W.p M) by unfold flagsOf; rw [ite_eq_left ho]] at hpre
  have hfit1 : MerkleFits (reg m1 .rdi) W.cx.sh.b (W.row i) (W.blkR (W.row i)).length m1.dmem := by
    rw [hrdi1, hm1]; exact hfit
  rw [hka]
  refine (to_xchgL (liftL_segIn (fun q hq ↦ ?_) fun q hq ↦ .inl (hstk1 q hq)) hpa hpre (by simp) (stack_le hE)
    ⟨_, hfit1⟩).monoR fun s₂ hs ↦ ?_
  · rcases hq with hq | hq | hq
    · exact .inl (.inl (hstk1 q hq))
    · rw [hrdi1] at hq; exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨"memcpy", by simp, hq⟩)))))
  rcases hs with hs | ⟨g, hA⟩
  · exact .inl hs
  obtain ⟨hf1, hf2, hf3⟩ := cX_flag (m := m1) (B := x.1) (np := W.np) (up := W.units) (ups := ups)
    (fp := some (flagsPtr W.p M, flagsLen W.p M)) (f := W.row i) (xs := W.blkR (W.row i)) hA
  rw [hrdi1] at hf1 hf2 hf3
  obtain ⟨⟨-, hsh, hbl', -⟩, -⟩ := hA.p
  have h25 : (g 25).toNat = W.cx.sh.b :=
    Nat.pow_right_injective (le_refl 2) (hbl'.1.symm.trans (hsh.2.2.1.trans (Absorb.fits_rows hpre hfit1)))
  refine .inr (.inl ⟨by decide, xchg_atomicAt hpa hA (by rw [hf3]; exact flag_merkleL hf1 hf2),
    step1_mono (cX_xchg hpa hpre (stack_le hE) hA) fun s₃ ⟨g', hA', h25'⟩ ↦ ?_⟩)
  obtain ⟨hcb, hlink⟩ := h.claimed hE hZ hpa hG hN hcl hi1 hi2 hc hR hlater hn hp hcE hRE hkE hsame ho ht hR0 hRM hpre
    hfit hnd hns hA' (by rw [h25']; exact h25)
  have hnx : W.next c i 0 s = liftStep c (W.step c (W.first0 + i)) s := rfl
  rw [hnx]
  exact ⟨⟨⟨⟨hcl, hi1, hi2⟩, hp, hstk, hcb.1, hcb.2.1, hcb.2.2.1⟩, by
    rw [ite_eq_right (by decide)]; exact hCase _ _ _ _ _ hcb⟩, hlink⟩

/-- **The first segment left open** (a named premise): `SinkWin.Seg0` at an entry where the flags are not allocated. -/
def Seg0New (exe : Executable) (W : SinkWin) (Case : Claim → Nat → MachineData → Nat → MachineState → St → Prop) :
    Prop :=
  ∀ c i m0 st s σ₀, W.At Case c i m0 0 st s → W.CallAt i m0 σ₀ st.data.dmem → ¬ OnceDone W.p st.data.dmem →
    W.SegOk exe Case c i m0 0 st s fun st₂ ↦ ∃ σ₁, RtLink W.rt W.S W.J W.H m0 σ₀ σ₁ st.data.dmem st₂.data.dmem

/-- **The first segment** (`SinkWin.Seg0`) from its case where the flags are not allocated. -/
theorem Ok.seg0_of_new (h : W.Ok) (hE : W.Env sb ups kq Sl Sh Sm Sc S0) (hZ : W.Env0)
    (hnew : W.Seg0New Host.exe W.Case) : W.Seg0 Host.exe W.Case := by
  intro c i m0 st s σ₀ hAt hc
  by_cases ho : OnceDone W.p st.data.dmem
  · refine h.seg0_done hE hZ (fun c i m0 st s hB ↦ ?_) hAt hc ho
    unfold Case
    rw [ite_eq_left rfl]
    exact hB
  · exact hnew c i m0 st s σ₀ hAt hc ho

end

end SinkWin

end

#guard_axioms claimed_mem
#guard_axioms SinkWin.Ok.apre
#guard_axioms SinkWin.Ok.ready_mem
#guard_axioms SinkWin.Ok.claimed_call
#guard_axioms SinkWin.Ok.claimed
#guard_axioms SinkWin.Ok.seg0_done
#guard_axioms SinkWin.Ok.seg0_of_new

end ProverAsm.Commit.X64.Keep
