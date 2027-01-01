module

public import ProverAsm.Transcript.X64Tier.Announce.Dup
public import ProverAsm.Transcript.X64Tier.DuplexCut
public import ProverAsm.Heavy

/-!
# `announce_public` inlined into `cpu::prove_execution` meets its contract

`start_step`: the sizes loaded into registers (3004 to 3014), the state before the first scalar (`St`). `sites_step`:
the eight scalars, `duplex` before the fifth (3014 to 3265). `end_step`: the two words set for `commit_keeping` (3265 to
3267), `AnnouncePost`.

**`announce_spec`**: with `prove_execution`'s code placed at `k`, the fragment meets `AnnounceSpec`.
-/

namespace ProverAsm.Transcript.X64Tier.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.Transcript NativeProver.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt frameWord)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- The scalars' ghosts at the start: the sizes in the frame. -/
def vS (m : MachineData) (j : Nat) : BitVec 64 := (sizesOf m).getD (j - 20) 0

theorem vS_eq (m : MachineData) {j : Nat} (hj : j < 8) :
    vS m (20 + j) = BitVec.ofNat 64 (frameWord m (sizeSlots.getD j 0)) := by
  interval_cases j <;> rfl

/-- A word in memory, byte by byte. -/
theorem bytes_of_wordAt [Kraken.Labels] {d : DataMem} {a : BitVec 64} {x : Nat}
    (h : ProverAsm.Runtime.WordAt d a 8 x) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 x) i) := by
  let env : Env := Env.ofMachine ({ fsBase := 0, dmem := d } : MachineData) [(a, 8)]
  have hb : env.base 0 = a := rfl
  have h1 : env.load 0 0 8 = BitVec.ofNat 64 x := load_of_wordAt (by
    rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h)
  have h2 := byteOf_load (env := env) (r := 0) (off := 0) (t := i) (n := 8) hi (Nat.le_refl _)
  rw [h1, hb, Nat.zero_add] at h2
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  rw [h2, show env.mem0 = d from rfl, hy]
  rfl

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {m : MachineData}

/-- **The stack, the frame and the round constants at the start are held.** -/
theorem base_of (hS : 16 ≤ S) (h : ProveFrame rt S σ m) : Base rt S σ m := by
  obtain ⟨hal, hrt, hnw, hfr, hown, hgot, hrc, hrcn, hrco, hrca⟩ := h
  have h1 := hrt.1.1
  have hnw' : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hnw
  have hbN : (frameAt m 8 - BitVec.ofNat 64 S).toNat = (rspOf m).toNat + 8 - S := by
    rw [Fragment.sub_toNat (by rw [Init.slotN hnw (by decide)]; omega), Init.slotN hnw (by decide)]
  have hsN := Fragment.sub_toNat h1
  have hstkN : NoWrap (stkFrame m S).1 (stkFrame m S).2 := by
    show (frameAt m 8 - BitVec.ofNat 64 S).toNat + (S + 2880) ≤ 2 ^ 64
    rw [hbN, (stk_sum h1 hnw').1]
    exact hnw'
  -- a byte of the region is a stack byte or a frame byte
  have hcase : ∀ p, InRange (stkFrame m S).1 (stkFrame m S).2 p →
      scratchRet m S p ∨ ∃ i < 2888, p = frameAt m i := fun p hp => by
    rw [inRange_iff hstkN] at hp
    replace hp : (frameAt m 8 - BitVec.ofNat 64 S).toNat ≤ p.toNat ∧
      p.toNat < (frameAt m 8 - BitVec.ofNat 64 S).toNat + (S + 2880) := hp
    rw [hbN, (stk_sum h1 hnw').1] at hp
    by_cases hlo : p.toNat < (rspOf m).toNat
    · refine .inl ?_
      unfold scratchRet
      rw [inRange_iff (by rw [hsN]; omega), hsN]
      omega
    · refine .inr ⟨p.toNat - (rspOf m).toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
      rw [Init.slotN hnw (by omega)]
      omega
  refine ⟨hal, h1, hS, hnw, hrt.2.2.1, fun p hp => ?_, fun l hl i hi hp => ?_, fun i hi => ⟨hrco i hi, ?_⟩, hrcn, ?_,
    hrc⟩
  · rcases hcase p hp with hp | ⟨i, hi, rfl⟩
    · refine ⟨hrt.2.2.2.1 p hp, ?_⟩
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
      exact hrt.1.2.2 j hj
    · exact ⟨hown i hi, hfr i hi⟩
  · rcases hcase _ hp with hp | ⟨j, hj, he⟩
    · exact hrt.2.2.2.2.2 l hl i hi hp
    · exact hgot l hl i hi (by rw [he]; exact ProverAsm.Transcript.X64Tier.inRange_add _ hj)
  · have := BytesAt.mapped hrc
    rw [Init.length_rc] at this
    exact this i hi
  · unfold Apart at hrca ⊢
    rw [hsN] at hrca
    show _ ∨ (frameAt m 8 - BitVec.ofNat 64 S).toNat + (S + 2880) ≤ _
    rw [hbN, (stk_sum h1 hnw').1]
    show _ + rcSize ≤ (frameAt m 8 - BitVec.ofNat 64 S).toNat ∨ _
    rw [hbN]
    omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ : RtState} {sponge : Sponge} {m : MachineData}

/-- **The sizes loaded**: the state before the first scalar, from the start's. -/
theorem start_step (hp : Placed code k) (hS : 16 ≤ S) (h : AnnouncePre rt S σ sponge m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 3014) ∧ Base rt S σ st.data ∧
      rspOf st.data = rspOf m ∧ Kept m.dmem st.data.dmem ∧
      SameOutside m.dmem st.data.dmem (InRange (frameAt m 192) 8) ∧
      St rt S σ st.data σ sponge [] ⟨0, 1⟩ st.data ∧ RegsHold st.data (vS m) (rspR :: s0.regs) st.data ∧
      WordsHold st.data (vS m) [w6, w7] st.data) ⟨m, Host.addrOf (k + 3004)⟩ := by
  have hb := base_of hS h.base
  have hnw := h.base.noWrap
  have hlow := hb.low
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hrt := h.base.rtPre
  obtain ⟨g, hge⟩ : ∃ g, g = gS m (vS m) 0 0 := ⟨_, rfl⟩
  have hreg : (c0.envAt k g m).regions = [(Fragment.fragBase m, 2896)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (c0.envAt k g m) = gS m (vS m) 0 0 j := by rw [hge]; exact fun _ => rfl
  have h0 : (c0.envAt k g m).regions[0]? = some (Fragment.fragBase m, 2896) := by rw [hreg]; rfl
  have hb0 : (c0.envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hsome := frame_some hb (d := m) fun p hp => hp.2
  have hwfE : (c0.envAt k g m).WFRo := by rw [hge]; exact cutF_wf (by omega) hnw hsome
  -- the sizes' words
  have hsz : ∀ j < 8, ∀ i < 8, m.dmem.get? (frameAt m (sizeSlots.getD j 0 + i)) = some (byteOf (vS m (20 + j)) i) := by
    intro j hj i hi
    have hle : sizeSlots.getD j 0 + 8 ≤ 2888 := by
      have : ∀ j < 8, sizeSlots.getD j 0 + 8 ≤ 2888 := by decide
      exact this j hj
    have hwa : ProverAsm.Runtime.WordAt m.dmem (frameAt m (sizeSlots.getD j 0)) 8
        (frameWord m (sizeSlots.getD j 0)) :=
      ⟨fun i hi => by
        rw [Init.frame_add]
        exact h.base.frame _ (by omega), rfl⟩
    have := bytes_of_wordAt hwa hi
    rw [Init.frame_add] at this
    rw [this]
    exact congrArg (fun x => some (byteOf x i)) (vS_eq m hj).symm
  have hmatch : Match (c0.envAt k g m) c0.S m := by
    obtain ⟨ht, hc⟩ := fs_words h.ps.1 h.ground
    rw [hge]
    refine cutF_match (fun q hq => ?_) (by simp) (fun w hw' i hi => ?_) (by decide)
    · simp only [List.mem_singleton] at hq
      subst hq
      show rspOf m = Fragment.fragBase m + BitVec.ofInt 64 8
      exact (BitVec.sub_add_cancel _ _).symm
    · rcases List.mem_append.mp hw' with hw' | hw'
      · simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · have := ht i hi
          rwa [Init.frame_add] at this
        · have := hc i hi
          rw [Init.frame_add, h.pending, show 960 + (232 + i) = 1192 + i by omega] at this
          exact this
      · simp only [w7, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hsz 0 (by decide) i hi
        · exact hsz 1 (by decide) i hi
        · exact hsz 2 (by decide) i hi
        · exact hsz 3 (by decide) i hi
        · exact hsz 4 (by decide) i hi
        · exact hsz 5 (by decide) i hi
        · exact hsz 6 (by decide) i hi
        · exact hsz 7 (by decide) i hi
  refine walk_then hp wL hwfE ⟨trivial, trivial⟩ (st := ⟨m, Host.addrOf (k + 3004)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => .done _ ⟨hpc1, ?_⟩, trivial⟩
  obtain ⟨l1, l2, l3⟩ := wL_ok
  have hk := hm.kept_ro hwfE
  have hregs := regs_of_leaf hv hb0 hm l2 (by decide)
  have hrsp : rspOf st1.data = rspOf m := by
    refine (hregs rspR List.mem_cons_self).trans ?_
    show Fragment.fragBase m + BitVec.ofInt 64 8 = _
    exact BitVec.sub_add_cancel _ _
  have hfrE : ∀ o, frameAt st1.data o = frameAt m o := fun o => by unfold frameAt; rw [hrsp]
  have hs : SameOutside m.dmem st1.data.dmem (InRange (frameAt m 192) 8) :=
    (hm.sameOutside_within hwfE l1).mono fun a ha => by
      obtain ⟨q, hq, e1, e2⟩ := Init.lim_addr h0 (by omega) (by decide) ha
      rw [List.mem_singleton] at hq
      subst hq
      exact (Init.slot_inRange (o := 192) (n := 8) hnw (by decide) (by decide)).mpr (by simp only at e1 e2; omega)
  have hHeld : ∀ a, InRange (frameAt m 192) 8 a → Held σ m a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
    rw [Init.frame_add]
    exact hb.slot_held (by omega)
  have hstkE : stkFrame st1.data S = stkFrame m S := by unfold stkFrame; rw [hfrE]
  have hinv : rt.Inv σ st1.data.dmem := rt.inv_frame σ _ _ hrt.2.1 fun p hp => hs p fun ha => (hHeld p ha).1 hp
  have hla : LiveApart σ st1.data.dmem := LibcWitness.LiveApart.kept hrt.2.2.1 hk
  have hgot : GotSlots σ st1.data.dmem := LibcWitness.GotSlots.frame hrt.2.2.2.2.1 fun l hl i hi => hs _ fun ha => by
    obtain ⟨j, hj, he⟩ := ProverAsm.Commit.X64.InRange.exists ha
    rw [Init.frame_add] at he
    refine h.base.got l hl i hi ?_
    rw [he]
    exact ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)
  have hheld1 : ∀ p, Held σ m p → Held σ st1.data p := fun p hp => ⟨hp.1, hk p hp.2⟩
  have hrc1 : RcAt st1.data.dmem := by
    refine BytesAt.keep hb.rc hs fun i hi ha => ?_
    have hi' : i < rcSize := Init.length_rc ▸ hi
    have h2 := not_inRange_of_apart hb.rcApart hb.rcNoWrap hb.stk_noWrap hi'
    refine h2 (hb.stk_iff.mpr ?_)
    have h3 := (Init.slot_inRange (o := 192) (n := 8) hnw (by decide) (by decide)).mp ha
    clear ha hi h2
    omega
  have hb1 : Base rt S σ st1.data :=
    ⟨by rw [hrsp]; exact hb.align, by rw [hrsp]; exact hlow, hS, by rw [hrsp]; exact hnw, hla,
      fun p hp => hheld1 p (hb.held p (by rwa [hstkE] at hp)), by rw [hstkE]; exact hb.got,
      fun i hi => hheld1 _ (hb.rcHeld i hi), hb.rcNoWrap, by rw [hstkE]; exact hb.rcApart, hrc1⟩
  have hblk : (⟨0, 1⟩ : VecHdr).block 1 = [] := rfl
  have hps1 : ProverStateAt σ st1.data.dmem (frameAt st1.data 960) sponge [] [] (heapOf ⟨0, 1⟩) := by
    rw [hfrE]
    refine ProverStateAt.keep_fs_rt h.ps (FsAt.keep h.ps.1 hs fun i hi ha => ?_) hs (fun p hp => ⟨fun hin => ?_, ?_⟩)
      fun b hb' => ?_
    · have hi' : i < 240 := hi
      have h3 := (Init.slot_inRange (o := 192) (n := 8) hnw (by decide) (by decide)).mp ha
      rw [Init.frame_add, Init.slotN hnw (by omega)] at h3
      omega
    · have h2 : InRange (frameAt m 960 + BitVec.ofNat 64 240) 48 p := hin
      rw [Init.frame_add, show 960 + 240 = 1200 by omega] at h2
      have h3 := (Init.slot_inRange (o := 192) (n := 8) hnw (by decide) (by decide)).mp hp
      have h4 := (Init.slot_inRange (o := 1200) (n := 48) hnw (by decide) (by decide)).mp h2
      omega
    · rintro ⟨b, hb', -⟩
      rw [heapOf_blocks, hblk] at hb'
      cases hb'
    · rw [heapOf_blocks, hblk] at hb'
      cases hb'
  have hevE : ∀ q, ev st1.data (vS m) q = ev m (vS m) q := fun q => by
    cases q with
    | ptr r o => show Fragment.fragBase st1.data + _ = Fragment.fragBase m + _; unfold Fragment.fragBase; rw [hrsp]
    | _ => rfl
  refine ⟨hb1, hrsp, hk, hs, ⟨hm.df.trans h.df, hinv, hla, hgot, ⟨rfl, rfl⟩, fun p hp => .inl hp,
    (fun b hb' => by rw [hblk] at hb'; cases hb'), hps1, fun _ _ hp => hp, fun _ _ => rfl, fun _ hb' => hb',
    fun _ hb' => .inl hb', fun _ _ hp => hp⟩,
    fun q hq => (hregs q hq).trans (hevE _).symm, fun w hw i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [hfrE, hevE]
  rcases hw with rfl | rfl
  · refine (Init.slot_written h0 hm (o := 192) (by decide) (fun i hi => l3 i hi) i hi).trans ?_
    exact congrArg (fun x => some (byteOf x i)) (ev_eval hv hb0 rfl)
  · refine (hs _ fun ha => ?_).trans (hsz 7 (by decide) i hi)
    have h3 := (Init.slot_inRange (o := 192) (n := 8) hnw (by decide) (by decide)).mp ha
    rw [show w7.off - 8 + i = 136 + i from rfl, Init.slotN hnw (by omega)] at h3
    omega

/-- Runs one after the other, each to its goal or a stop. -/
theorem ev_then {P Q Stp : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun st ↦ P st ∨ Stp st) st)
    (f : ∀ st, P st → Eventually (step1 Host.exe) (fun st ↦ Q st ∨ Stp st) st) :
    Eventually (step1 Host.exe) (fun st ↦ Q st ∨ Stp st) st :=
  h.bind fun st1 h1 => h1.elim (f st1) fun hs => .done _ (.inr hs)

/-- **One scalar**, the new sponge and proof as variables. -/
theorem one_step {Stp : MachineState → Prop} (hp : Placed code k) (hRS : ReserveFull Stp rt Sr) (hSr : Sr + 16 ≤ S) (hb : Base rt S σ m) {j : Nat}
    {v : Nat → BitVec 64} {s : Site} {T1 T2 TR TW : SState} (ok : SiteOk s T1 T2 TR TW) (hwf : s.wf = true)
    (hw : WordsHold m v s.words m) {σ1 : RtState} {pv : VecHdr} {proof : List UInt8} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + s.i)) (hst : St rt S σ m σ1 sponge proof pv st.data)
    (hr : RegsHold m v (rspR :: s.regs) st.data) (hg : sponge.ground = none) (hn : sponge.pending.length = s.n)
    (hj : proof.length = 24 * j) (hj8 : j < 8) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ s' p' σ' pv', st'.pc = Host.addrOf (k + s.iN) ∧
      St rt S σ m σ' s' p' pv' st'.data ∧ RegsHold m v (rspR :: s.regsN) st'.data ∧
      s' = observed sponge (sizeE (v s.val)) ∧ p' = proof ++ (sizeE (v s.val)).toBytes ∧ s'.ground = none ∧
      s'.pending.length = s.n + 1 ∧ p'.length = 24 * (j + 1)) ∨ Stp st') st := by
  have h4 := (Site.wf_spec hwf).1
  refine (store_step hp hRS (by omega) hSr hb ok hwf hw hpc hst hr hg hn).mono fun st' h => h.imp_left
    fun ⟨p1, ⟨σ', pv', h1⟩, h2⟩ =>
    ⟨_, _, σ', pv', p1, h1, h2, rfl, rfl, (AddRoot.observed_ground _ _).trans hg, ?_, ?_⟩
  · exact (AddRoot.observed_length (by omega) _).trans (congrArg (· + 1) hn)
  · rw [List.length_append, hj, sizeE_length]
    omega

omit [Host] in
theorem wf0 : s0.wf = true := by decide +kernel
omit [Host] in
theorem wf1 : s1.wf = true := by decide +kernel
omit [Host] in
theorem wf2 : s2.wf = true := by decide +kernel
omit [Host] in
theorem wf3 : s3.wf = true := by decide +kernel
omit [Host] in
theorem wf4 : s4.wf = true := by decide +kernel
omit [Host] in
theorem wf5 : s5.wf = true := by decide +kernel
omit [Host] in
theorem wf6 : s6.wf = true := by decide +kernel
omit [Host] in
theorem wf7 : s7.wf = true := by decide +kernel

/-- **The eight scalars**, from the state before the first (3014) to 3265. -/
theorem sites_step {Stp : MachineState → Prop} (hp : Placed code k) (hD : DuplexSpec) (hRS : ReserveFull Stp rt Sr) (hSr : Sr + 16 ≤ S)
    (hSd : duplexStack + 16 ≤ S) (hb : Base rt S σ m) {v : Nat → BitVec 64} (hw : WordsHold m v [w6, w7] m)
    (hg : sponge.ground = none) (hn : sponge.pending = []) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3014))
    (hst : St rt S σ m σ sponge [] ⟨0, 1⟩ st.data) (hr : RegsHold m v (rspR :: s0.regs) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 3265) ∧
      After rt S σ m v (announced sponge [v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27])
        (announcedBytes [v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27]) r8 st'.data) ∨ Stp st') st := by
  have hw7 : WordsHold m v [w7] m := fun w hm => hw w (List.mem_cons_of_mem _ hm)
  have n0 : sponge.pending.length = 0 := by rw [hn]; rfl
  refine ev_then (one_step hp hRS hSr hb ok0 wf0 hw hpc hst hr hg n0 (j := 0) rfl (by decide))
    fun st1 ⟨a1, b1, _, _, p1, h1, r1', ea1, eb1, g1, n1, l1⟩ => ?_
  refine ev_then (one_step hp hRS hSr hb ok1 wf1 hw p1 h1 r1' g1 n1 l1 (by decide))
    fun st2 ⟨a2, b2, _, _, p2, h2, r2', ea2, eb2, g2, n2, l2⟩ => ?_
  refine ev_then (one_step hp hRS hSr hb ok2 wf2 hw p2 h2 r2' g2 n2 l2 (by decide))
    fun st3 ⟨a3, b3, _, _, p3, h3, r3', ea3, eb3, g3, n3, l3⟩ => ?_
  refine ev_then (one_step hp hRS hSr hb ok3 wf3 hw p3 h3 r3' g3 n3 l3 (by decide))
    fun st4 ⟨a4, b4, _, _, p4, h4, r4', ea4, eb4, g4, n4, l4⟩ => ?_
  refine ev_then ((dup_step hp hD hSd hb hw p4 h4 r4' g4 n4).mono fun _ h => .inl h) fun st5 ⟨p5, h5, r5'⟩ => ?_
  obtain ⟨a5, e5⟩ : ∃ a, a = duplexed a4 := ⟨_, rfl⟩
  have g5 : a5.ground = none := by rw [e5, Duplex.duplexed_eq]; exact g4
  have n5 : a5.pending.length = 0 := by rw [e5, Duplex.duplexed_eq]; rfl
  rw [← e5] at h5
  refine ev_then (one_step hp hRS hSr hb ok4 wf4 hw p5 h5 r5' g5 n5 l4 (by decide))
    fun st6 ⟨a6, b6, _, _, p6, h6, r6', ea6, eb6, g6, n6, l6⟩ => ?_
  refine ev_then (one_step hp hRS hSr hb ok5 wf5 hw p6 h6 r6' g6 n6 l6 (by decide))
    fun st7 ⟨a7, b7, _, _, p7, h7, r7', ea7, eb7, g7, n7, l7⟩ => ?_
  refine ev_then (one_step hp hRS hSr hb ok6 wf6 hw p7 h7 r7' g7 n7 l7 (by decide))
    fun st8 ⟨a8, b8, _, _, p8, h8, r8', ea8, eb8, g8, n8, l8⟩ => ?_
  refine (one_step hp hRS hSr hb ok7 wf7 hw7 p8 h8 r8' g8 n8 l8 (by decide)).mono fun st9 h => h.imp_left
    fun ⟨a9, b9, σ9, pv9, p9, h9, r9', ea9, eb9, _, _, _⟩ => ⟨p9, ⟨σ9, pv9, ?_⟩, r9'⟩
  rw [e5, observed_duplexed n4] at ea6
  replace ea1 : a1 = observed sponge (sizeE (v 20)) := ea1
  replace ea2 : a2 = observed a1 (sizeE (v 21)) := ea2
  replace ea3 : a3 = observed a2 (sizeE (v 22)) := ea3
  replace ea4 : a4 = observed a3 (sizeE (v 23)) := ea4
  replace ea6 : a6 = observed a4 (sizeE (v 24)) := ea6
  replace ea7 : a7 = observed a6 (sizeE (v 25)) := ea7
  replace ea8 : a8 = observed a7 (sizeE (v 26)) := ea8
  replace ea9 : a9 = observed a8 (sizeE (v 27)) := ea9
  replace eb1 : b1 = [] ++ (sizeE (v 20)).toBytes := eb1
  replace eb2 : b2 = b1 ++ (sizeE (v 21)).toBytes := eb2
  replace eb3 : b3 = b2 ++ (sizeE (v 22)).toBytes := eb3
  replace eb4 : b4 = b3 ++ (sizeE (v 23)).toBytes := eb4
  replace eb6 : b6 = b4 ++ (sizeE (v 24)).toBytes := eb6
  replace eb7 : b7 = b6 ++ (sizeE (v 25)).toBytes := eb7
  replace eb8 : b8 = b7 ++ (sizeE (v 26)).toBytes := eb8
  replace eb9 : b9 = b8 ++ (sizeE (v 27)).toBytes := eb9
  have ha : announced sponge [v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27] = a9 := by
    simp only [announced, List.foldl_cons, List.foldl_nil, ea9, ea8, ea7, ea6, ea4, ea3, ea2, ea1]
  have hbs : announcedBytes [v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27] = b9 := by
    simp only [announcedBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.append_assoc, eb9, eb8, eb7, eb6, eb4, eb3, eb2, eb1]
  rw [ha, hbs]
  exact h9

/-- **The last two words**, from 3265: the state at `commit_keeping`'s start, RBP and the two words set. -/
theorem end_step (hp : Placed code k) (hb : Base rt S σ m) {v : Nat → BitVec 64} {σ' : RtState} {proof : List UInt8}
    {pv : VecHdr} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3265))
    (hst : St rt S σ m σ' sponge proof pv st.data) (hr : RegsHold m v (rspR :: r8) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3267) ∧ st'.data.df = false ∧
      rspOf st'.data = rspOf m ∧ reg st'.data .rbp = BitVec.ofNat 64 (2 ^ 61 - 1) ∧
      rt.Inv σ' st'.data.dmem ∧ LiveApart σ' st'.data.dmem ∧ GotSlots σ' st'.data.dmem ∧
      ProverStateAt σ' st'.data.dmem (frameAt m 960) sponge proof [] (heapOf pv) ∧
      KeptOff σ.own m.dmem st'.data.dmem ∧ HoleKept m st'.data ∧
      SameOutside m.dmem st'.data.dmem fun p ↦ Wr σ S m p ∨ InRange (frameAt m 848) 8 p ∨ InRange (frameAt m 880) 8 p)
      st := by
  have hnw := hb.noWrap
  have hlow := hb.low
  have hfb := Fragment.fragBase_toNat (m := m) (by have := hb.low16; omega)
  have h16 := hb.low16
  obtain ⟨g, hge⟩ : ∃ g, g = gS m v 0 0 := ⟨_, rfl⟩
  have hreg : (c8.envAt k g st.data).regions = [(Fragment.fragBase m, 2896)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (c8.envAt k g st.data) = gS m v 0 0 j := by rw [hge]; exact fun _ => rfl
  have h0 : (c8.envAt k g st.data).regions[0]? = some (Fragment.fragBase m, 2896) := by rw [hreg]; rfl
  have hb0 : (c8.envAt k g st.data).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hsome := frame_some hb (d := st.data) fun p hp => (hst.held hp).1
  have hwfE : (c8.envAt k g st.data).WFRo := by rw [hge]; exact cutF_wf (by omega) hnw hsome
  have hmatch : Match (c8.envAt k g st.data) c8.S st.data := by
    rw [hge]
    exact cutF_match hr (by decide) (fun w hw => by cases hw) (by decide)
  refine walk_then hp wE hwfE ⟨trivial, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, _, hpc1⟩ => .done _ ⟨hpc1, ?_⟩, trivial⟩
  obtain ⟨l1, l2, -, -⟩ := wE_ok
  have hk := hm.kept_ro hwfE
  have hregs := regs_of_leaf hv hb0 hm l2 (by decide)
  have hslots : ∀ a, InLim (c8.envAt k g st.data) [(0, 856, 864), (0, 888, 896)] a →
      InRange (frameAt m 848) 8 a ∨ InRange (frameAt m 880) 8 a := fun a ha => by
    obtain ⟨q, hq, e1, e2⟩ := Init.lim_addr h0 (by omega) (by decide) ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ((Init.slot_inRange (o := 848) (n := 8) hnw (by decide) (by decide)).mpr
        (by simp only at e1 e2; omega))
    · exact .inr ((Init.slot_inRange (o := 880) (n := 8) hnw (by decide) (by decide)).mpr
        (by simp only at e1 e2; omega))
  have hs := (hm.sameOutside_within hwfE l1).mono hslots
  have hnum : ∀ a, InRange (frameAt m 848) 8 a ∨ InRange (frameAt m 880) 8 a →
      (rspOf m).toNat + 848 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + 888 := fun a ha => by
    rcases ha with ha | ha
    · have := (Init.slot_inRange (o := 848) (n := 8) hnw (by decide) (by decide)).mp ha
      omega
    · have := (Init.slot_inRange (o := 880) (n := 8) hnw (by decide) (by decide)).mp ha
      omega
  have hHeld : ∀ a, InRange (frameAt m 848) 8 a ∨ InRange (frameAt m 880) 8 a → Held σ m a := fun a ha => by
    have h1 := hnum a ha
    have h2 := hb.slot_held (o := a.toNat - (rspOf m).toNat) (by omega)
    rwa [show frameAt m (a.toNat - (rspOf m).toNat) = a from BitVec.eq_of_toNat_eq (by
      rw [Init.slotN hnw (by omega)]; omega)] at h2
  refine ⟨hm.df.trans hst.df, ?_, hregs (.rbp, .lit 2305843009213693951) (List.mem_cons_of_mem _ List.mem_cons_self),
    ?_, ?_, ?_, ?_, ?_, fun p h1 h2 => hole_of hs (fun a ha => (hst.held (hHeld a ha)).1) p h1 (hst.hole p h1 h2), ?_⟩
  · refine (hregs rspR List.mem_cons_self).trans ?_
    show Fragment.fragBase m + BitVec.ofInt 64 8 = _
    exact BitVec.sub_add_cancel _ _
  · exact rt.inv_frame σ' _ _ hst.inv fun p hp => hs p fun ha => (hHeld p ha).not_rt (hst.own p hp)
  · exact LibcWitness.LiveApart.kept hst.liveApart hk
  · refine LibcWitness.GotSlots.frame hst.got fun l hl i hi => hs _ fun ha => ?_
    have h1 := hnum _ ha
    exact hb.got l hl i hi (hb.stk_iff.mpr (by omega))
  · refine ProverStateAt.keep_fs_rt hst.ps (FsAt.keep hst.ps.1 hs fun i hi ha => ?_) hs
      (fun p hp => ⟨fun hin => ?_, ?_⟩) fun b hb' => ?_
    · have hi' : i < 240 := hi
      have h3 := hnum _ ha
      rw [Init.frame_add, Init.slotN hnw (by omega)] at h3
      omega
    · have h2 : InRange (frameAt m 960 + BitVec.ofNat 64 240) 48 p := hin
      rw [Init.frame_add, show 960 + 240 = 1200 by omega] at h2
      have h3 := hnum _ hp
      have h4 := (Init.slot_inRange (o := 1200) (n := 48) hnw (by decide) (by decide)).mp h2
      omega
    · rintro ⟨b, hb', hin⟩
      rw [heapOf_blocks] at hb'
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      exact (hHeld _ hp).not_rt (hst.blk b hb' i hi)
    · rw [heapOf_blocks] at hb'
      exact (hst.block b hb').1
  · exact fun p h1 h2 => hk p (hst.kept p h1 h2)
  · exact (hst.same.trans hs).mono fun _ h => h

/-- **The announcement meets its contract**, with `prove_execution`'s code placed. -/
theorem announce_spec (hp : Placed code k) (Stp : MachineState → Prop) (rt : Runtime) (S Sr : Nat) :
    AnnounceSpec Stp rt S Sr (Host.addrOf (k + 3004)) (Host.addrOf (k + 3267)) := by
  intro hSd hSr hD hRS σ sponge m h
  have hS : 16 ≤ S := by omega
  have hnw := h.base.noWrap
  refine ev_then ((start_step hp hS h).mono fun _ h => .inl h) fun st1 ⟨p1, hb, hrsp, hk1, hs1, h1, r1', hw⟩ => ?_
  refine ev_then (sites_step hp hD hRS hSr hSd hb hw h.ground h.pending p1 h1 r1') fun st2 ⟨p2, ⟨σ', pv, h2⟩, r2'⟩ => ?_
  have hfrE : ∀ o, frameAt st1.data o = frameAt m o := fun o => by unfold frameAt; rw [hrsp]
  have hxs : [vS m 20, vS m 21, vS m 22, vS m 23, vS m 24, vS m 25, vS m 26, vS m 27] = sizesOf m := rfl
  rw [hxs] at h2
  refine (end_step hp hb p2 h2 r2').mono fun st3 ⟨p3, e1, e2, e3, e4, e5, e6, e7, e8, e10, e9⟩ => .inl ⟨p3, σ', pv, ?_⟩
  have hrt : ∀ p, Rt0 σ st1.data p → σ.own p ∨ (m.dmem.get? p).isNone := fun p hp => hp.imp_right fun hn => by
    cases hc : m.dmem.get? p with
    | none => rfl
    | some y =>
      have := hk1 p (by rw [hc]; rfl)
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  rw [hfrE] at e7
  have hground : ∀ (xs : List (BitVec 64)) (s : Sponge), s.ground = none → (announced s xs).ground = none := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun s h => ih _ ((AddRoot.observed_ground s _).trans h)
  refine ⟨e1, e2.trans hrsp, e3, e4, e5, e6, h2.threads, h2.live, h2.newLive, fun p hp => hrt p (h2.own p hp), e7,
    hground _ _ h.ground, fun b hb' i hi => hrt _ (h2.blk b hb' i hi), fun p h3 h4 => e8 p h3 (hk1 p h4),
    fun p h3 h4 => e10 p h3 (hole_of hs1 (fun a ha => ?_) p h3 h4), ?_⟩
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
    rw [Init.frame_add]
    exact h.base.frame _ (by omega)
  have hin : ∀ s ∈ announceSlots, ∀ p, InRange (frameAt m s.1) s.2 p →
      InRegions (announceSlots.map fun s ↦ (frameAt m s.1, s.2)) p := fun s hs p hp =>
    ⟨(frameAt m s.1, s.2), List.mem_map.mpr ⟨s, hs, rfl⟩, hp⟩
  refine (hs1.trans e9).mono fun p hp => ?_
  rcases hp with hp | (hp | hp | hp | hp) | hp | hp
  · exact .inr (.inr (.inr (hin (192, 8) (by decide) p hp)))
  · exact (hrt p hp).imp_right .inl
  · have h3 := hb.low_iff.mp hp
    rw [hrsp] at h3
    have h4 := hb.low
    rw [hrsp] at h4
    clear hp
    by_cases hlo : p.toNat < (rspOf m).toNat
    · refine .inr (.inr (.inl ?_))
      unfold scratch
      have hsN := Fragment.sub_toNat h4
      rw [inRange_iff (by rw [hsN]; omega), hsN]
      omega
    · refine .inr (.inr (.inr (hin (0, 8) (by decide) p ?_)))
      exact (Init.slot_inRange (o := 0) (n := 8) hnw (by decide) (by decide)).mpr (by omega)
  · rw [hfrE] at hp
    exact .inr (.inr (.inr (hin (960, 288) (by decide) p hp)))
  · rw [hfrE] at hp
    exact .inr (.inr (.inr (hin (480, 24) (by decide) p hp)))
  · rw [hfrE] at hp
    exact .inr (.inr (.inr (hin (848, 8) (by decide) p hp)))
  · rw [hfrE] at hp
    exact .inr (.inr (.inr (hin (880, 8) (by decide) p hp)))

end

end

end ProverAsm.Transcript.X64Tier.Announce
