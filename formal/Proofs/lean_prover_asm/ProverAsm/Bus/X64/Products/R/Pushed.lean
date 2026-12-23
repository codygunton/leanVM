module

public import ProverAsm.Bus.X64.Products.R.Push

/-!
# `gkr::prove_products_with`: a root pushed

From a push's head (`push0`, `push2`) the leaf writes the root's 24 bytes after the proof's (own
region 1, in the proof's block) and the proof's length 24 more (`PushedAt`), and the next
`ps.add_scalar` begins:

- `PsAt.push`: the `ProverState` after the push, its proof the root's bytes longer;
- `push_to`: from a push's head to a cut, the root pushed, under edge ghosts that keep `PR`'s;
  `push_ln`, to the next lane store (`push0 → ln2`), fewer than four scalars waiting;
- `dx2_ln2`, `rv2_push2`: the root of tree 2's lane store after `duplex`, its push after
  `do_reserve_and_handle`.
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverAsm.Transcript.X64Tier (InRange.exists InRange.of_off Disjoint.head_apart FsAt.keep VecHdrAt.keep
  BytesAt.keep BytesVecAt.keep BlocksLive.keep pairwise_mem)
open ProverAsm.Statement.TranscriptTier (duplexed)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **The `ProverState` across a push**: memory changed only in the stack, the proof's length
(`256(ps)`) and the 24 bytes after the proof's (`hR`, `p` the proof's pointer), which hold `x`'s
bytes, the length 24 more, within the capacity (`hroom`): its proof `x`'s bytes longer. -/
theorem PsAt.push (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} {sp : Sponge} {bytes : List UInt8} {x : E}
    (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) {p : BitVec 64}
    (hp : WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 p.toNat)
    (hroom : ∃ c, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 c ∧ (a.ps.proof ++ bytes).length + 24 ≤ c)
    (hR : ∀ y, R y → scratchRet m0 S y ∨ InRange (reg m0 .rdx + BitVec.ofNat 64 256) 8 y ∨
      InRange (p + BitVec.ofNat 64 (a.ps.proof ++ bytes).length) 24 y)
    (hlen : WordAt d'.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 16#64) 8 ((a.ps.proof ++ bytes).length + 24))
    (hx : BytesAt d'.dmem (p + BitVec.ofNat 64 (a.ps.proof ++ bytes).length) x.toBytes) :
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp (bytes ++ x.toBytes) d' := by
  obtain ⟨pv, ⟨hfs, hpf, hoh, hol, hsl, hslots, hdj⟩, hprov, hrc⟩ := h
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw : NoWrap (reg m0 .rdx) 288 := (region_ok hpre hps).1
  have hnw' : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := hnw
  obtain rfl : pv.ptr = p := BitVec.eq_of_toNat_eq (hpf.1.2.1.2.symm.trans hp.2)
  obtain ⟨c, hc, hle⟩ := hroom
  obtain rfl : c = pv.cap.toNat := hc.2.symm.trans hpf.1.1.2
  have hc0 : pv.cap ≠ 0 := fun h0 => by rw [h0] at hle; simp at hle
  have hblk : (pv.ptr, 1 * pv.cap.toNat) ∈ pv.block 1 := by
    simp only [TranscriptTier.VecHdr.block]
    split
    · exact absurd ‹_› hc0
    · exact List.mem_singleton_self _
  have hnwB : pv.ptr.toNat + 1 * pv.cap.toNat ≤ 2 ^ 64 := (hpf.2.1 _ hblk).2.2
  let ob := a.ps.heap.openings.block TranscriptTier.vecSize
  let sl := a.ps.heap.slots.flatMap (·.block 1)
  have e : ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks = pv.block 1 ++ (ob ++ sl) :=
    List.append_assoc _ _ _
  have hdj' := hdj
  rw [e] at hdj'
  have hap : Apart (reg m0 .rdx) 288 pv.ptr (1 * pv.cap.toNat) :=
    Disjoint.head_apart hdj' _ (List.mem_append_left _ hblk)
  have hpw := (List.pairwise_append.mp (List.pairwise_cons.mp hdj'.2).2).2.2
  have hapP : pv.ptr.toNat + 1 * pv.cap.toNat ≤ (reg m0 .rdx).toNat ∨ (reg m0 .rdx).toNat + 288 ≤ pv.ptr.toNat := by
    unfold Apart at hap; omega
  /- a byte written: the stack's, the length word's or one of the 24 after the proof's, in bytes -/
  have hRn : ∀ y, R y → scratchRet m0 S y ∨
      ((reg m0 .rdx).toNat + 256 ≤ y.toNat ∧ y.toNat < (reg m0 .rdx).toNat + 264) ∨
      (pv.ptr.toNat + (a.ps.proof ++ bytes).length ≤ y.toNat ∧
        y.toNat < pv.ptr.toNat + (a.ps.proof ++ bytes).length + 24) := by
    intro y hy
    rcases hR y hy with h | h | h
    · exact .inl h
    · have e256 : (reg m0 .rdx + BitVec.ofNat 64 256).toNat = (reg m0 .rdx).toNat + 256 :=
        toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e256]; omega), e256] at h
      exact .inr (.inl ⟨h.1, by omega⟩)
    · have eL : (pv.ptr + BitVec.ofNat 64 (a.ps.proof ++ bytes).length).toNat =
          pv.ptr.toNat + (a.ps.proof ++ bytes).length := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [eL]; omega), eL] at h
      exact .inr (.inr ⟨h.1, by omega⟩)
  /- the `ProverState`'s bytes but the length word -/
  have hRps : ∀ i < 288, (i < 256 ∨ 264 ≤ i) → ¬R (reg m0 .rdx + BitVec.ofNat 64 i) := by
    intro i hi hi' hr
    have ey : (reg m0 .rdx + BitVec.ofNat 64 i).toNat = (reg m0 .rdx).toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hRn _ hr with h | h | h
    · exact regions_not_stack hpre ⟨_, hps, inRange_add_self hi⟩ h
    · omega
    · omega
  /- the proof's bytes so far -/
  have hRold : ∀ i < (a.ps.proof ++ bytes).length, ¬R (pv.ptr + BitVec.ofNat 64 i) := by
    intro i hi hr
    have ey : (pv.ptr + BitVec.ofNat 64 i).toNat = pv.ptr.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hRn _ hr with h | h | h
    · exact (proof_heap hpre hprov ⟨_, hblk, by rw [inRange_iff hnwB, ey]; omega⟩).2 h
    · omega
    · omega
  /- the other blocks: apart from the `ProverState` and the proof's block -/
  have hRoth : ∀ b ∈ ob ++ sl, ∀ y, InRange b.1 b.2 y → ¬R y := by
    intro b hb y hy hr
    have hb' : b ∈ pv.block 1 ++ (ob ++ sl) := List.mem_append_right _ hb
    have hnwb : b.1.toNat + b.2 ≤ 2 ^ 64 := hdj'.1 b (List.mem_cons_of_mem _ hb')
    rw [inRange_iff hnwb] at hy
    have h1 := Disjoint.head_apart hdj' b hb'
    have h2 := hpw _ hblk b hb
    unfold Apart at h1 h2
    rcases hRn _ hr with h | h | h
    · have hent : b ∈ a.ps.heap.blocks := by
        rcases List.mem_append.mp hb with hb | hb
        · exact List.mem_append_left _ (List.mem_append_right _ hb)
        · exact List.mem_append_right _ hb
      exact regions_not_stack hpre ⟨b, by
        simp only [ProductsArgs.regions, List.mem_append]
        exact .inl (.inr (List.mem_cons_of_mem _ hent)), (inRange_iff hnwb).mpr hy⟩ h
    · simp only [TranscriptTier.psSize] at h1; omega
    · simp only at h2; omega
  have hvs : TranscriptTier.vecSize = 24 := rfl
  have hL : (a.ps.proof ++ (bytes ++ x.toBytes)).length = (a.ps.proof ++ bytes).length + 24 := by
    simp only [List.length_append, LayoutTables.E_toBytes_length]
    omega
  refine ⟨pv, ⟨FsAt.keep hfs hs fun i hi => hRps i (by
      have : ProverAsm.Statement.Transcript.stateSize = 240 := rfl
      omega) (.inl (by
      have : ProverAsm.Statement.Transcript.stateSize = 240 := rfl
      omega)),
    ⟨⟨ProverAsm.Transcript.X64Tier.WordAt.keep hpf.1.1 hs fun i hi => by
        rw [addr_add]
        exact hRps _ (by show 240 + i < 288; omega) (.inl (by show 240 + i < 256; omega)),
      ProverAsm.Transcript.X64Tier.WordAt.keep hpf.1.2.1 hs fun i hi => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]
        exact hRps _ (by show 240 + (8 + i) < 288; omega) (.inl (by show 240 + (8 + i) < 256; omega)),
      by rw [hL]; exact hlen, by rw [hL]; exact hle⟩,
      BlocksLive.keep hpf.2.1 hk, by
        rw [← List.append_assoc]
        exact ProverAsm.Transcript.X64Tier.BytesAt.append (BytesAt.keep hpf.2.2 hs hRold) hx⟩,
    VecHdrAt.keep hoh hs fun i hi => by
      rw [addr_add]
      exact hRps _ (by rw [hvs] at hi; show 264 + i < 288; omega) (.inr (by show 264 ≤ 264 + i; omega)),
    BlocksLive.keep hol hk, hsl, fun i hi hi' => ?_, hdj⟩,
    hprov.imp_right fun hh b hb => ⟨fun i hi => hk _ ((hh b hb).1 i hi), (hh b hb).2.1, (hh b hb).2.2⟩,
    BytesAt.keep hrc hs fun i hi hr => ?_⟩
  · -- an opening: its header in the openings' block, its bytes in its own
    obtain ⟨hh, hlv, hby'⟩ := hslots i hi hi'
    refine ⟨VecHdrAt.keep hh hs fun j hj => ?_, BlocksLive.keep hlv hk, BytesAt.keep hby' hs fun j hj => ?_⟩
    · rw [addr_add]
      have hlt : i < a.ps.heap.openings.cap.toNat := Nat.lt_of_lt_of_le hi hoh.2.2.2
      obtain ⟨b, hb, hxb⟩ := vec_byte (size := TranscriptTier.vecSize) (len := i + 1) hlt (by
        show TranscriptTier.vecSize * i + j < TranscriptTier.vecSize * (i + 1)
        rw [hvs] at hj ⊢
        omega)
      exact hRoth b (List.mem_append_left _ hb) _ hxb
    · obtain ⟨b, hb, hxb⟩ := vec_byte (size := 1) (len := a.ps.openings[i].length) (i := j) hh.2.2.2 (by omega)
      exact hRoth b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hb⟩)) _ hxb
  · -- the round constants
    have hlen' : ProverAsm.Statement.Keccak.rcBytes.length = TranscriptTier.rcSize :=
      ProverAsm.Keccak.X64.Scalar.rcBytes_length
    have hxr : InRange TranscriptTier.rcAddr TranscriptTier.rcSize (TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
      inRange_add_self (hlen' ▸ hi)
    have hrc' : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
        (TranscriptTier.rcAddr + BitVec.ofNat 64 i) := ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hxr⟩
    rcases hR _ hr with h | h | h
    · exact regionsRc_not_stack hpre hrc' h
    · exact rc_not_regions hpre hxr ⟨_, hps, InRange.of_off (m := 288) h (by decide) hnw⟩
    · exact psRc_not_heap hpre (.inr hxr) (proof_heap hpre hprov ⟨_, hblk, InRange.of_off h (by omega) hnwB⟩).1

/-- **From a push's head**, the root of tree `t` pushed (`PushedAt`: its bytes after the proof's,
own region 1, the length 24 more), to the cut `B` under the edge's ghosts `σ`, which keep those below
144 and the values' length (`hσ`): `PR` with the root sent, the sponge the one that observed it,
and the lanes carried give `B`'s own facts `Q'` (`hQ`); `B`'s new regions, aliases and bounds given. -/
theorem push_to (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) (hA0 : A.rs[own 0]? = some (3, 288)) {gE : Nat}
    (hA1 : A.rs[own 1]? = some (gE, 24)) (hAd : A.dirty.tail = [(24, 0, 1)])
    (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hAal : A.S.aliases.lookup tail = some (own 1, 0))
    (hBt : ∀ g, (B.regions g)[24]? = some (g taskG, 1)) (hBd : (24, 0, 1) ∈ B.dirty)
    {L : (Nat → BitVec 64) → Prop} {x : E} {xg : Nat} (hxl : ∀ g, L g → XLanes x xg g)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a L x kr sp bytes g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} (hok : edgeOk2 σ A B p Sy lims = true) (hkeys : KeepsBase σ = true)
    (hσ : ∀ j, (j < 144 ∨ j = 423) → gOf σ (A.envAt k g st.data) j = g j)
    (hLσ : L g → L (gOf σ (A.envAt k g st.data)))
    (hpush : PushedAt Sy xg) (hw : writesWithin Sy pushLim = true)
    {Q' : (Nat → BitVec 64) → MachineData → Prop}
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : PR rt S σ0 m0 T pool wp cell dtpoff sc a kr (ProverAsm.Statement.Transcript.observed sp x)
        (bytes ++ x.toBytes) (ProverAsm.Statement.Transcript.observed sp x)
        (gOf σ (A.envAt k g st.data)) st'.data →
      L (gOf σ (A.envAt k g st.data)) → Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  obtain ⟨⟨hpr, hla, hroom⟩, h145⟩ := hA.p.2
  have hfx := hA.fixed
  have hg := hσ
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hreg0 : (A.envAt k g st.data).regions[own 0]? = some (g 3, 288) := regions_some hA0
  have hreg1 : (A.envAt k g st.data).regions[own 1]? = some (g gE, 24) := regions_some hA1
  have hbase0 : (A.envAt k g st.data).base (own 0) = reg m0 .rdx := (Env.base_eq hreg0).trans h3
  obtain ⟨σr, hrt, -, -, -, ⟨pv, hP, hprov, -⟩, -⟩ := hpr.rt
  have hpf := hP.2.1
  obtain ⟨lc, lp, ll⟩ := ps_loads hbase0 hpf.1
  have hlen := hpf.1.2.2.2
  obtain ⟨c, hc, hle⟩ := hroom
  obtain rfl : c = pv.cap.toNat := hc.2.symm.trans hpf.1.1.2
  have hc0 : pv.cap ≠ 0 := fun h0 => by rw [h0] at hle; simp at hle
  have hblk : (pv.ptr, 1 * pv.cap.toNat) ∈ pv.block 1 := by
    simp only [TranscriptTier.VecHdr.block]
    split
    · exact absurd ‹_› hc0
    · exact List.mem_singleton_self _
  have hnwB : pv.ptr.toNat + 1 * pv.cap.toNat ≤ 2 ^ 64 := (hpf.2.1 _ hblk).2.2
  have h24 : (a.ps.proof ++ bytes).length + 24 < 2 ^ 64 := Nat.lt_of_le_of_lt hle pv.cap.isLt
  have hlenN : (a.ps.proof ++ bytes).length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 24) h24
  have h145' : g 145 = BitVec.ofNat 64 (a.ps.proof ++ bytes).length :=
    BitVec.eq_of_toNat_eq (by rw [h145, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenN])
  /- own region 1: the 24 bytes after the proof's -/
  have hgE : g gE = pv.ptr + BitVec.ofNat 64 (a.ps.proof ++ bytes).length := by
    have := hA.m.aliases tail (own 1) 0 hAal
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Env.base_eq hreg1] at this
    rw [← this]
    simp only [tail, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (A.envAt k g st.data).load (own 0) 248 8 = pv.ptr from lp,
      show (A.envAt k g st.data).vars 145 = g 145 from rfl, h145']
  have heL : (pv.ptr + BitVec.ofNat 64 (a.ps.proof ++ bytes).length).toNat =
      pv.ptr.toNat + (a.ps.proof ++ bytes).length := toNat_add_ofNat _ _ (by omega)
  have hown1 : ∀ y, InRange (g gE) 24 y → InRange pv.ptr (1 * pv.cap.toNat) y := fun y hy => by
    rw [hgE] at hy
    exact InRange.of_off hy (by omega) hnwB
  /- the writes: the stack, the length word, the 24 bytes -/
  have hR : ∀ y, InLim (A.envAt k g st.data) pushLim y → scratchRet m0 S y ∨
      InRange (reg m0 .rdx + BitVec.ofNat 64 256) 8 y ∨ InRange (g gE) 24 y := by
    intro y hy
    rcases inLim_append.mp hy with h | ⟨q, hq, b, sz, hrb, h1, h2⟩
    · exact .inl (E.stackLim_scratch hpre hS hAs hfx hb (by decide) h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      have e256 : (reg m0 .rdx + BitVec.ofNat 64 256).toNat = (reg m0 .rdx).toNat + 256 :=
        toNat_add_ofNat _ _ (by omega)
      exact .inr (.inl ((inRange_iff (by rw [e256]; omega)).mpr ⟨by rw [e256]; simp only at h1; omega,
        by rw [e256]; simp only at h2; omega⟩))
    · rw [hreg1] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      exact .inr (.inr ((inRange_iff (by rw [hgE, heL]; omega)).mpr ⟨by simp only at h1; omega,
        by simp only at h2; omega⟩))
  /- after the push: the length word, the root's bytes -/
  have hlen' : WordAt st'.data.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 16#64) 8
      ((a.ps.proof ++ bytes).length + 24) := by
    obtain ⟨v, hv, hpv⟩ := hpush.2
    have hw8 := word_at hm hreg0 (off := 256) (by decide) hpv
    rw [h3] at hw8
    have hu := usizeAt_of_bytes (d := st'.data.dmem) (a := reg m0 .rdx + BitVec.ofNat 64 256) hw8
    have ev : v.eval (A.envAt k g st.data) = BitVec.ofNat 64 ((a.ps.proof ++ bytes).length + 24) := by
      simp only [lenSyms, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] <;>
        rw [show (A.envAt k g st.data).vars 145 = g 145 from rfl, h145', ← BitVec.ofNat_add]
      rw [Nat.add_comm]
    rw [ev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24] at hu
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
    exact wordAt_of_usizeAt hu
  have hx : BytesAt st'.data.dmem (pv.ptr + BitVec.ofNat 64 (a.ps.proof ++ bytes).length) x.toBytes := by
    intro i hi
    rw [LayoutTables.E_toBytes_length] at hi
    rw [← hgE, hm.mem (own 1) (g gE) 24 hreg1 i hi]
    unfold memByte
    rw [hpush.1 i hi]
    have hj : i / 8 < 3 := by omega
    show some (Sym.byteOf (g (xg + i / 8)) (i % 8)) = _
    rw [show xg + i / 8 = xg + (⟨i / 8, hj⟩ : Fin 3).val from rfl, hxl g hla ⟨i / 8, hj⟩,
      byteOf_limb _ _ (Nat.mod_lt _ (by decide)),
      show 8 * (⟨i / 8, hj⟩ : Fin 3).val + i % 8 = i from Nat.div_add_mod i 8, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [LayoutTables.E_toBytes_length]; exact hi), Option.getD_some]
  /- `PR` after the push -/
  have hRP : ∀ y, InLim (A.envAt k g st.data) pushLim y → scratchRet m0 S y ∨
      (InRegions (a.regions m0) y ∧ ¬InRegions (freedB a) y) ∨ ProofBlk m0 st.data y := by
    intro y hy
    rcases hR y hy with h | h | h
    · exact .inl h
    · have hin : InRange (reg m0 .rdx) 288 y := InRange.of_off h (by decide) hnw3
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact .inr (.inl ⟨⟨_, hps, hin⟩, (ps_apart hpre).2 i hi⟩)
    · exact .inr (.inr ⟨pv, hpf.1.1, hpf.1.2.1, _, hblk, hown1 y h⟩)
  have hhdr : ∀ i < 16, ¬InLim (A.envAt k g st.data) pushLim (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := by
    intro i hi hy
    have ey : (reg m0 .rdx + BitVec.ofNat 64 (240 + i)).toNat = (reg m0 .rdx).toNat + (240 + i) :=
      toNat_add_ofNat _ _ (by omega)
    have hin : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := inRange_add_self (by omega)
    rcases hR _ hy with h | h | h
    · exact regions_not_stack hpre ⟨_, hps, hin⟩ h
    · have e256 : (reg m0 .rdx + BitVec.ofNat 64 256).toNat = (reg m0 .rdx).toNat + 256 :=
        toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e256]; omega), e256, ey] at h
      omega
    · obtain ⟨-, -, -, -, -, -, hdj⟩ := hP
      have hap := Disjoint.head_apart hdj _ (List.mem_append_left _ (List.mem_append_left _ hblk))
      exact not_both (region_ok hpre hps).1 hnwB hap hin (hown1 _ h)
  have hb' : Base m0 (gOf σ (A.envAt k g st.data)) st'.data :=
    Base.next (fun j hj => gOf_base hkeys hj) hb (hm.df.trans hb.df)
  have hpr' := PR.frameP hpre hpr hb'
    (fun j hj => hg j (by
      rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj
      · decide
      · decide
      · fin_cases t <;> decide
      · omega))
    hso hk hRP hhdr hpr.rest.send fun σ' hp => PsAt.push hpre hp hso hk hpf.1.2.1 ⟨_, hpf.1.1, hle⟩
      (fun y hy => (hR y hy).imp_right (Or.imp_right fun h => by rw [← hgE]; exact h)) hlen' hx
  have hla' := hLσ hla
  refine pstep hpre hS hAs hBs hA hm hpc hok hkeys (fun q hq => ?_) hfr hal hbd (hQ hpr' hla')
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`, the 24 bytes
    simp only [hAd, lims, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (hAt g) (hBt _) hBd (hg taskG (.inl (by decide))) h)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => ?_
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg1] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      have hx' : InRange (g gE) 24 x :=
        (inRange_iff (by rw [hgE, heL]; omega)).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩
      refine .inr ?_
      rcases (proof_heap hpre hprov ⟨_, hblk, hown1 x hx'⟩).1 with (h | h | ⟨i, hi, h⟩) | h
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩)))))
      · exact .inr (freed_regions h)

/-- **The `ProverState`'s alias** at a cut `B` whose region `own 0` is the `ProverState` (ghost 3),
under ghosts that keep it. -/
theorem ps_alias {B : Cut2} (hB0 : B.rs[own 0]? = some (3, 288)) (hBa : B.aliases.tail = psA)
    {g' : Nat → BitVec 64} {d : MachineData} :
    ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hBa] at hq
  simp only [psA, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  show g' 3 = _
  rw [Env.base_eq (show (B.envAt k g' d).regions[own 0]? = _ from regions_some hB0),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **From a push's head to the next lane store** (`push0 → ln2`): the root of tree `t` pushed
(`push_to`), fewer than four scalars waiting (`hcond`), the count loaded at the edge (ghost 144):
`PL` for the next root `x'`, the sponge the one that observed the root, its bytes sent. -/
theorem push_ln (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) (hA0 : A.rs[own 0]? = some (3, 288)) {gE : Nat}
    (hA1 : A.rs[own 1]? = some (gE, 24)) (hAd : A.dirty.tail = [(24, 0, 1)])
    (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hAal : A.S.aliases.lookup tail = some (own 1, 0))
    (hB0 : B.rs[own 0]? = some (3, 288)) (hBl : B.rs.length ≤ 26) (hBt : ∀ g, (B.regions g)[24]? = some (g taskG, 1))
    (hBd : (24, 0, 1) ∈ B.dirty) (hBa : B.aliases.tail = psA)
    (hBb : B.bounds.drop 17 = [(.bin .shl .W64 cnt (.lit 2), 13)])
    {L : (Nat → BitVec 64) → Prop} (hL : LKeep L) {x : E} {xg : Nat} (hxl : ∀ g, L g → XLanes x xg g)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a L x kr sp bytes g d) g st)
    {x' : E} {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [(144, ldp 232)] A B 26 Sy lims = true) (hpush : PushedAt Sy xg)
    (hw : writesWithin Sy pushLim = true)
    (hcond : (SBool.cmp .eq .W64 (ldp 232) (.lit 4)).not.eval (A.envAt k g st.data) = true) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a L x' kr
        (ProverAsm.Statement.Transcript.observed sp x) (bytes ++ x.toBytes)
        (ProverAsm.Statement.Transcript.observed sp x) g d)
      (gOf [(144, ldp 232)] (A.envAt k g st.data)) st' := by
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hbase0 : (A.envAt k g st.data).base (own 0) = reg m0 .rdx := (Env.base_eq (regions_some hA0)).trans h3
  obtain ⟨σ, -, -, -, -, ⟨pv, hP, -, -⟩, -⟩ := hA.p.2.1.1.rt
  /- the count: fewer than four -/
  have hcnt : gOf [(144, ldp 232)] (A.envAt k g st.data) 144 =
      BitVec.ofNat 64 (ProverAsm.Statement.Transcript.observed sp x).pending.length := by
    show (A.envAt k g st.data).load (own 0) 232 8 = _
    exact ProverAsm.Transcript.X64Tier.load_count (by rw [hbase0]; exact hP.1)
  have hle4 := ProverAsm.Transcript.X64Tier.FsAt.count_le hP.1
  have hne4 : (ProverAsm.Statement.Transcript.observed sp x).pending.length ≠ 4 := by
    intro h4
    simp only [ldp, SBool.eval, CmpOp.apply, Sym.eval, Bool.not_eq_true'] at hcond
    rw [show (A.envAt k g st.data).load (own 0) 232 8 = _ from hcnt, h4] at hcond
    exact absurd hcond (by decide)
  have hlt : (ProverAsm.Statement.Transcript.observed sp x).pending.length < 4 := by omega
  have h144 : (gOf [(144, ldp 232)] (A.envAt k g st.data) 144).toNat =
      (ProverAsm.Statement.Transcript.observed sp x).pending.length := by
    rw [hcnt, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine push_to hpre hS hAs hBs hA0 hA1 hAd hAt hAal hBt hBd hxl hA hm hpc hok (by decide)
    (fun j hj => cntσ_keep (by omega)) (hL _ _ fun j hj => cntσ_keep (by omega)) hpush hw (fresh2_none hBl) (ps_alias hB0 hBa) (fun q hq => ?_)
    fun hpr' hla' => ⟨hpr', hla', rfl, hlt, h144⟩
  -- the bound: `4 c < 13`
  rw [hBb] at hq
  obtain rfl := List.mem_singleton.mp hq
  have hsh := ProverAsm.Transcript.X64Tier.shl_two (v := gOf [(144, ldp 232)] (A.envAt k g st.data) 144)
    (by omega)
  show ((Sym.bin .shl .W64 (.var 144) (.lit 2)).eval
    (B.envAt k (gOf [(144, ldp 232)] (A.envAt k g st.data)) st'.data)).toNat < 13
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
  rw [show (B.envAt k (gOf [(144, ldp 232)] (A.envAt k g st.data)) st'.data).vars 144 =
    gOf [(144, ldp 232)] (A.envAt k g st.data) 144 from rfl, hsh.2, BitVec.toNat_ofNat]
  omega

/-- **`push0 → ln2`**: the root of tree 0 pushed, fewer than four scalars waiting, the lane store of
the root of tree 2. -/
theorem push0_ln2 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) push0
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 0) kr sp bytes g d) g st)
    (hm : Match (push0.envAt k g st.data) wkPush0.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + ln2.i))
    (hcond : (SBool.cmp .eq .W64 (ldp 232) (.lit 4)).not.eval (push0.envAt k g st.data) = true) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) ln2
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 2) kr
        (ProverAsm.Statement.Transcript.observed sp (root a 0)) (bytes ++ (root a 0).toBytes)
        (ProverAsm.Statement.Transcript.observed sp (root a 0)) g d)
      (gOf [(144, ldp 232)] (push0.envAt k g st.data)) st' :=
  push_ln hpre hS cut2_std ln_std rfl rfl rfl cut3_task (by decide) rfl (by decide) ln_task
    (by decide) rfl rfl lanesAt_keep (fun _ h => h.xlanes 0) hA hm hpc okPush0Ln2 pushedPush0.1 pushedPush0.2.1 hcond

/-- **`dx2 → ln2`**: after `duplex`, no scalar waiting, the lane store of the root of tree 2. -/
theorem dx2_ln2 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) dx2
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes (duplexed sp) g d ∧
        LanesAt a g ∧ sp.pending.length = 4) g st)
    (hm : Match (dx2.envAt k g st.data) wkDx2.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + ln2.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) ln2
      (fun g d => Base m0 g d ∧
        PL rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 2) kr sp bytes (duplexed sp) g d)
      (gOf [(144, ldp 232)] (dx2.envAt k g st.data)) st' :=
  have h4 := hA.p.2.2.2
  to_ln (A := dx2) (B := ln2) hpre hS cut2_std ln_std rfl rfl rfl cut3_task rfl (by decide) ln_task (by decide)
    rfl rfl lanesAt_keep (hA.mapP fun h => ⟨h.1, h.2.1, h.2.2.1⟩) hm hpc okDx2Ln2 stkDx2
    (ProverAsm.Transcript.X64Tier.observed_duplexed h4 _) (by rw [show (duplexed sp).pending = [] from rfl]; decide)

/-- **`ln0 → push0`**: with `c` scalars waiting (`ln0`'s walk `wkLn0 c`) and room for 24 bytes, the
root of tree 0 stored, its push. -/
theorem ln0_push0 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) ln0
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 0) (.send (root a 0) kr) sp bytes h g d)
      g st)
    {c : Nat} (hc : (g 144).toNat = c) (hm : Match (ln0.envAt k g st.data) (wkLn0 c).2 st'.data)
    (hpc : st'.pc = Host.addrOf (k + push0.i)) (hcond : fullC.eval (ln0.envAt k g st.data) = false) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) push0
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 0) kr sp bytes g d)
      (gOf (pushσ 146) (ln0.envAt k g st.data)) st' :=
  have hok := (okLn0 c (by have := hA.p.2.2.2.2.1; have := hA.p.2.2.2.2.2; omega)).1
  ln_push hpre hS ln_std cut2_std rfl rfl rfl ln_task rfl (by decide) (by decide) rfl rfl rfl cut3_task
    (by decide) rfl (List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])) (by decide) lanesAt_keep
    (fun _ h => h.xlanes 0) hA hc hm
    hpc hok.2.1 hok.2.2.2.1 hok.2.2.2.2.2 hcond

/-- **`ln2 → push2`**: with `c` scalars waiting (`ln2`'s walk `wkLn2 c`) and room for 24 bytes, the
root of tree 2 stored, its push. -/
theorem ln2_push2 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) ln2
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 2) (.send (root a 2) kr) sp bytes h g d)
      g st)
    {c : Nat} (hc : (g 144).toNat = c) (hm : Match (ln2.envAt k g st.data) (wkLn2 c).2 st'.data)
    (hpc : st'.pc = Host.addrOf (k + push2.i)) (hcond : fullC.eval (ln2.envAt k g st.data) = false) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) push2
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 2) kr sp bytes g d)
      (gOf (pushσ 147) (ln2.envAt k g st.data)) st' :=
  have hok := (okLn2 c (by have := hA.p.2.2.2.2.1; have := hA.p.2.2.2.2.2; omega)).1
  ln_push hpre hS ln_std cut2_std rfl rfl rfl ln_task rfl (by decide) (by decide) rfl rfl rfl cut3_task
    (by decide) rfl (List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])) (by decide) lanesAt_keep
    (fun _ h => h.xlanes 2) hA hc hm
    hpc hok.2.1 hok.2.2.2.1 hok.2.2.2.2.2 hcond

/-- **`rv2 → push2`**: after `do_reserve_and_handle`, the root of tree 2's push. -/
theorem rv2_push2 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) rv2
      (fun g d => Base m0 g d ∧ PV rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 2) kr sp bytes g d) g st)
    (hm : Match (rv2.envAt k g st.data) wkRv2.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + push2.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) push2
      (fun g d => Base m0 g d ∧ PH rt S σ0 m0 T pool wp cell dtpoff sc a (LanesAt a) (root a 2) kr sp bytes g d)
      (gOf (pushσ 147) (rv2.envAt k g st.data)) st' :=
  rv_push hpre hS cut2_std cut2_std rfl rfl rfl cut3_task rfl (by decide) (by decide) rfl rfl rfl cut3_task
    (by decide) rfl (List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length]))
    (by decide) lanesAt_keep hA hm hpc stkRv.2.2.1 stkRv.2.2.2 okRv2Push2

end

end

end ProverAsm.Bus.X64.Products.R
