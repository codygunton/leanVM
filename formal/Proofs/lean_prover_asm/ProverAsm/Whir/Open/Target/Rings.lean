module

public import ProverAsm.Whir.Open.Target.Back
public import ProverAsm.Whir.Open.Ring.Spec
import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The ring claim of the opening, from the batching challenge to the finished claim (x86-64)

`batch_rings`: from directive 1627 with `AtBatch` the run comes to directive 2271 with `AtRings`, or an allocation was refused: that of the powers' buffer, that of the ring claim's block, or the `realloc` that makes the block smaller.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Field.Lanes (lw0 lw1 lw2)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

open Statement.TranscriptTier (duplexStack DuplexSpec)
open ProverAsm.Contract.Bus.TableInputs (PowersSpec)

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {own : List (BitVec 64 × Nat)} {s : Sponge} {ws : List (Nat × Nat)} {s0 st st' : MachineState}
  {R : MachineState → Prop} {sb pt : BitVec 64 × Nat} {pw p q : BitVec 64} {cb ct : Nat} {sw : List E} {fs : List (Nat × Nat)} {f : Nat} {ws : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Bag'" => Bag rt S σ T pool wp tb cell sc a m0 d1 (kbOf a pt ct pw)
local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k

omit [Host] in
/-- **The finished claim is the model's.** -/
theorem claim_ring {d : DataMem} (B : Base a m0 pt ct pw d1) (hs : OwnSame (kbOf a pt ct pw) d1 d) (h : ClaimAt a pt ct ((coordinateWeights (ringDraw a).1).map (firstPower a * ·)) d p) : RingWeightAt d p (openRing a) := by
  obtain ⟨⟨h0, h1, h2⟩, h3⟩ := h
  have u := fun {x : BitVec 64} {v : Nat} (h : WordAt d x 8 v) ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h (word_lt h)
  have hp : EsAt d pt.1 a.point := (Eqs.ofOwn (n := 24 * a.point.length) hs (by
    by_cases hc : ct = 0
    · left
      have := B.cap.1
      omega
    · refine .inr ⟨pt, List.mem_append_right _ (List.mem_append_left _ ?_), rfl, ?_⟩
      · rw [ite_eq_right hc]
        exact List.mem_singleton_self _
      · rw [B.cap.2 hc]
        exact Nat.mul_le_mul_left _ B.cap.1)).es B.point
  refine ⟨⟨pt.1, ⟨ct, ?_, B.cap.1, B.buf.1⟩, u h1, u h2, B.buf.2.1, B.buf.2.2, hp.1, fun i hi ↦ ?_⟩, ?_, h3⟩
  · have := u h0
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · have he := (ProverAsm.Bus.X64.BalanceCallees.FoldHalves.esAt_get hp hi).2
    rw [List.flatMap_singleton] at he
    exact he
  · show ((coordinateWeights (ringDraw a).1).map _).toArray.size = 192
    rw [List.size_toArray, List.length_map, weights_len]

/-- **Directive 2271**, from what the stretch has there. -/
theorem rings_at (B : Base a m0 pt ct pw d1) (b : Bag' [] openFrame σ' own (batchDraw a).2 (backW a pw q p) st.data) (hp : (p, 4632) ∈ own) (hpn : (p, 4632) ∉ kbOf a pt ct pw)
    (h : ClaimAt a pt ct ((coordinateWeights (ringDraw a).1).map (firstPower a * ·)) st.data.dmem p) (h13 : reg st.data .r13 = 1#64) :
    AtRings rt S σ T pool wp tb cell sc a m0 σ' own st.data (p, 4632) pt (pw, 24 * (a.rest.length + 1)) ct (a.rest.length + 1) := by
  have hfr : openFreed (p, 4632) pt (pw, 24 * (a.rest.length + 1)) ct (a.rest.length + 1) = (p, 4632) :: ((if ct = 0 then [] else [pt]) ++ [(pw, 24 * (a.rest.length + 1))]) := by
    unfold openFreed
    rw [ite_eq_right (Nat.succ_ne_zero _)]
  have hnd : (taken ++ openFreed (p, 4632) pt (pw, 24 * (a.rest.length + 1)) ct (a.rest.length + 1)).Nodup := by
    rw [hfr]
    exact List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨hpn, B.nodup⟩)
  refine ⟨⟨b.hold.kept, fun w hw ↦ ?_, fun w hw ↦ ?_, fun x hx ↦ b.hold.taken x (List.mem_append_left _ hx), b.hold.same,
    ⟨_, a.psBufs, (by
      obtain ⟨_, ⟨hb, -⟩, -⟩ := b.hold.state.1
      exact ⟨rfl, rfl, hb, rfl⟩), b.hold.state, fun x hx ↦ b.hold.taken x (List.mem_append_right _ hx), by rw [List.append_nil]; exact hnd⟩, fun _ h ↦ absurd h List.not_mem_nil, ?_,
    ⟨Nat.le_refl _, B.cap.1, Nat.le_of_eq (powers_len a), B.cap.2, fun _ ↦ rfl⟩, claim_ring B b.same h,
    ((Eqs.ofOwn b.same (.inr ⟨_, pw_kb, rfl, Nat.le_refl _⟩)).mono (by rw [powers_len])).es B.powers⟩, h13⟩
  · simp only [openLate, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [b.get 16 rfl, b.get 72 rfl, b.get 216 rfl, b.get 256 rfl, b.get 280 rfl, b.get 336 rfl, b.get 18064 rfl]
  · simp only [midWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [b.get 168 rfl, b.get 128 rfl, b.get 144 rfl, b.get 184 rfl, b.get 192 rfl, b.get 272 rfl]
  · refine ⟨b.get 40 rfl, ⟨1, by decide, b.get 136 rfl⟩, (show 16 ≤ 4632 by decide), b.get 216 rfl, ⟨q.toNat + 4632, q.toNat, by omega, b.get 208 rfl, b.get 104 rfl⟩, ⟨?_, h.words.2.1⟩, ⟨b.get 344 rfl, b.get 352 rfl⟩, fun x hx ↦ ?_,
      (List.nodup_append.mp hnd).2.1⟩
    · have := h.words.1
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · rw [hfr] at hx
      exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hp) fun hx ↦ b.sub _ (List.mem_append_right _ hx)

/-- **The stretch's environment**, from the entry's premises and the runtime's contracts. -/
theorem env_of (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    {off : Nat} (hc : Contracts rt Sr tb cell off) (hSr : Sr + 8 + openFrame ≤ S) (hDS : duplexStack + 8 + openFrame ≤ S) (hDup : DuplexSpec) (hPow : PowersSpec rt Sr) (hsp : ∃ ks, Placed ProverX64V3Clmul.Runtime.EnteredSpanDrop.code ks) : Env' := by
  obtain ⟨-, -, c1, c2, c3, -, c4, -, c5, -, c6, -⟩ := hc
  have swap : ∀ {x f : Nat}, x + 8 + f ≤ S → x + (f + 8) ≤ S := fun {x f} h ↦ by rwa [Nat.add_assoc, Nat.add_comm 8 f] at h
  exact ⟨hp, hE, hI, htb, hn, swap hSr, swap hDS, c1, c2, c3, c4, c5, c6, hDup, hPow, hsp⟩

/-- **From 1627 to 2271**, or a refused allocation. The environment `RingEnv` and the cut `AtBatch` are not shown together: no state that has them both is given. -/
theorem batch_rings (E : Env') (h : AtBatch rt S σ T pool wp tb cell sc a m0 σ' st.data sb pt cb ct) (hpc : st.pc = Host.addrOf (k + 1627)) (hr : Reaches s0 st) (calls : List LibSite) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2271) ∧ ∃ σ'' own e pt pw ct cw, AtRings rt S σ T pool wp tb cell sc a m0 σ'' own st'.data e pt pw ct cw) ∨ StageStop (openStage k calls) s0 st') st := by
  refine to_powers E h hpc hr (calls := calls) (fun _ h ↦ .inr h) fun s1 σ1 pw hpc1 B b1 O hr1 ↦ ?_
  have hso := O.out
  have hcb := O.size.2
  refine to_block E b1 O hpc1 hr1 (calls := calls) (fun _ h ↦ .inr h) fun s2 σ2 own2 p hpc2 b2 hN hsb hsp h12 h13 hbp hbx h15 hr2 ↦ ?_
  have hct : (BitVec.ofNat 64 ct).toNat = ct := ofNat_wd (b2.get 192 rfl)
  have hq : (sb.1 + 1560#64).toNat = sb.1.toNat + 1560 := toNat_add_ofNat _ _ (by
    have := word_lt (b2.get 88 rfl)
    exact this)
  refine to_slices E B b2 hct h12 h13 hbp hbx h15 hpc2 hr2 fun s3 hpc3 b3 hax hcx g12 g13 g14 gbp g15 g5 hr3 ↦ ?_
  have hk1 : ClearT ((192, (lw0 (firstPower a)).toNat) :: (200, (lw1 (firstPower a)).toNat) :: (10280, ct) :: (10288, pt.1.toNat) :: (10296, a.point.length) :: (32, pw.toNat + 24) :: newW a sb cb pw p) [(13400, 4608)] :=
    ⟨192 :: 200 :: 10280 :: 10288 :: 10296 :: 32 :: newO, rfl, by decide +kernel⟩
  refine (eventually_reaches (slices_all E hk1 _ 0 s3 rfl (by decide) ⟨hpc3, ⟨b3, g12, g13, g14, gbp, g15, g5⟩, hax, hcx⟩)).bind fun s4 ⟨⟨hpc4, t4⟩, hr4⟩ ↦ ?_
  refine (eventually_reaches (sum_all E hk1 hpc4 t4)).bind fun s5 ⟨⟨hpc5, t5, l5⟩, hr5⟩ ↦ ?_
  refine (eventually_reaches (to_scale (cw := coordinateWeights (ringDraw a).1) E t5 l5 hpc5 rfl rfl hk1)).bind fun s6 ⟨⟨hpc6, hcx6, t6⟩, hr6⟩ ↦ ?_
  refine (eventually_reaches (scale_all E B.weights (weights_len _) (wo := 192 :: 200 :: 10280 :: 10288 :: 10296 :: 32 :: newO) rfl (by decide +kernel) hpc6 hcx6 t6)).bind fun s7 ⟨⟨hpc7, t7, l7, e7⟩, hr7⟩ ↦ ?_
  have hl : ((coordinateWeights (ringDraw a).1).map (firstPower a * ·)).length = 192 := by rw [List.length_map, weights_len]
  refine to_target E hN t7 l7 e7 hl hpc7 ((((hr3.trans hr4).trans hr5).trans hr6).trans hr7) fun s8 hpc8 b8 c8 f1 f2 f3 f4 hr8 ↦ ?_
  refine to_claims E hN hsb hsp hso hcb hl b8 c8 f1 f2 f3 hq f4 hpc8 hr8 fun s9 σ9 own9 hpc9 b9 hN9 c9 k1 k2 k3 k4 hr9 ↦ ?_
  refine to_store E hN9 hl b9 c9 k1 k2 k3 k4 hpc9 hr9 fun s10 hpc10 b10 c10 j1 j2 j3 hr10 ↦ ?_
  refine to_rings E hN9 hl b10 c10 j1 j2 j3 hpc10 hr10 (calls := calls) (fun _ h ↦ .inr h) fun s11 σ11 own11 p' hpc11 b11 n1 n2 c11 i1 _ ↦ ?_
  exact .done _ (.inl ⟨hpc11, σ11, own11, (p', 4632), pt, (pw, 24 * (a.rest.length + 1)), ct, a.rest.length + 1, rings_at B b11 n1 n2 c11 i1⟩)

/-- **The opening from its entry to directive 2271**, or a refused allocation. Its conditions are not shown together: no state that has them all, `OpenImage` among them, is given. -/
theorem entry_rings (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    {off : Nat} (hc : Contracts rt Sr tb cell off) (hSr : Sr + 8 + openFrame ≤ S) (hDS : duplexStack + 8 + openFrame ≤ S) (hDup : DuplexSpec) (hPow : PowersSpec rt Sr)
    (hsp : ∃ ks, Placed ProverX64V3Clmul.Runtime.EnteredSpanDrop.code ks) (calls : List LibSite) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 2271) ∧ ∃ σ' own e pt pw ct cw, AtRings rt S σ T pool wp tb cell sc a m0 σ' own st.data e pt pw ct cw) ∨
      StageStop (openStage k calls) ⟨m0, Host.addrOf k⟩ st) ⟨m0, Host.addrOf k⟩ :=
  (eventually_reaches (Ring.to_batch hp hE hI htb hn hc hSr hDS hDup calls)).bind fun _ ⟨h, hr⟩ ↦ h.elim
    (fun ⟨hpc, _, _, _, _, _, h⟩ ↦ batch_rings (env_of hp hE hI htb hn hc hSr hDS hDup hPow hsp) h hpc hr calls) fun h ↦ .done _ (.inr h)

end

#guard_axioms batch_rings
#guard_axioms entry_rings

end

end ProverAsm.Whir.Open.Target
