module

public import ProverAsm.Bus.X64.Products.Halve.Cuts
import ProverAsm.Bus.X64.Products.Two.Runs
import all ProverAsm.Bus.X64.Products.Two.Runs
import ProverAsm.Bus.X64.Products.Halve.Walks
import ProverAsm.Bus.X64.Products.Two.RunsCuts
import all ProverAsm.Bus.X64.Products.Two.RunsCuts
public import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.PathHeap
import ProverAsm.Bus.X64.Products.Kit.FrameCopy
import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The loops that halve a tree's runs of ones, whole (x86-64)

`halve_run`: from the head at one of the three places (`hv`) to the `Vec` of the halved runs that are not empty, or to a refused allocation. `second`: the loop once a run is kept. `first`: the loop before that.
-/

namespace ProverAsm.Bus.X64.Products.Halve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Gkr (coarsen)
open ProverAsm.Bus.X64.Products.Begin (add64 ofNat_word)
open ProverAsm.Bus.X64.Products.Round (shl_apply shr_apply sub_apply)
open ProverAsm.Bus.X64.Products.Two (stay_in refused word_nat eq_dec Vc gh up coarsen_append coarsen_length up_lt shl4 zero_eval cap_eval ranges_append ranges_copied errL zeroC capS tooC roomC slotA)
open ProverAsm.Bus.X64.LayoutTables.Pair (wordAt_of_usizeAt)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- **A tree's runs of ones** at `a`, in a block of `cp` runs that the stretch holds. -/
structure Src (hold : List (BitVec 64 × Nat)) (h0 : MachineData) (a : BitVec 64) (cp : Nat) (rs : List (Nat × Nat)) : Prop where
  ranges : RangesAt h0.dmem a rs
  held : ∀ x ∈ (Buf.mk a cp).block 16, x ∈ hold
  le : rs.length ≤ cp
  small : ∀ r ∈ rs, r.1 < 2 ^ 62 ∧ r.2 < 2 ^ 63
  few : rs.length ≤ 2 ^ 56

/-- **The registers of the second loop's end**, with the `Vec` of `c` runs in the buffer `V`. -/
structure En (C : Hv) (c : Nat) (V : Buf) (m : MachineData) : Prop where
  rax : reg m .rax = V.ptr
  len : reg m C.len = BitVec.ofNat 64 c
  cap : reg m .rsi = BitVec.ofNat 64 V.cap

/-- **The registers of the second loop.** -/
structure Rg (C : Hv) (c : Nat) (e : BitVec 64) (V : Buf) (m : MachineData) : Prop extends En C c V m where
  fin : reg m .rdx = e

section
variable [Kraken.Labels] {env : Env}

/-- **A run's halved bounds.** -/
theorem lo_eval {a : Nat} (ha : a < 2 ^ 63) (h23 : env.vars 23 = BitVec.ofNat 64 a) : loS.eval env = BitVec.ofNat 64 ((a + 2 ^ 1 - 1) / 2 ^ 1) := by
  show BinOp.sub.apply .W64 (env.vars 23) (BinOp.shr.apply .W64 (env.vars 23) (BitVec.ofNat 64 1)) = _
  rw [h23, shr_apply _ (by decide), sub_apply]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, ofNat_word (by omega), ofNat_word (by omega), Nat.shiftRight_eq_div_pow]
  omega

@[inherit_doc lo_eval] theorem hi_eval {b : Nat} (hb : b < 2 ^ 63) (h24 : env.vars 24 = BitVec.ofNat 64 b) : hiS.eval env = BitVec.ofNat 64 (b / 2 ^ 1) := by
  show BinOp.shr.apply .W64 (env.vars 24) (BitVec.ofNat 64 1) = _
  rw [h24, shr_apply _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, ofNat_word (by omega), ofNat_word (by omega), Nat.shiftRight_eq_div_pow]

/-- **Whether the halved run is empty.** -/
theorem skip_eval {r : Nat × Nat} (h1 : r.1 < 2 ^ 62) (h2 : r.2 < 2 ^ 63) (h23 : env.vars 23 = BitVec.ofNat 64 r.1) (h24 : env.vars 24 = BitVec.ofNat 64 r.2) : skipC.eval env = !decide ((up 1 r).1 < (up 1 r).2) := by
  show (!CmpOp.ult.apply .W64 (loS.eval env) (hiS.eval env)) = _
  rw [lo_eval (by omega) h23, hi_eval h2 h24, Begin.ult64]
  have := up_lt (n := 1) h1 h2 (by decide)
  unfold up at this ⊢
  rw [ofNat_word this.1, ofNat_word this.2]

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {own l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- A run as the code reads it, in its place. -/
theorem src_at (H : Home') {a : BitVec 64} {cp : Nat} {rs : List (Nat × Nat)} (Q : Src hold h0 a cp rs) {f : Nat} {m : MachineData} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) {i : Nat} (hi : i < rs.length) :
    Seen S m0 m.dmem (a + BitVec.ofNat 64 (16 * i), 16) ∧ (a, 16 * cp) ∈ l1 ++ pv.block 1 ++ l2 ∧ a + BitVec.ofNat 64 (16 * i) ≠ a + BitVec.ofNat 64 (16 * rs.length) ∧ ByteWord m.dmem (a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 rs[i].1) ∧
      ByteWord m.dmem (a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 rs[i].2) := by
  have hle := Q.le
  have hb : (a, 16 * cp) ∈ hold := Q.held _ (by rw [Buf.block, ite_eq_right (by show cp ≠ 0; omega)]; exact List.mem_singleton_self _)
  have hm := P.mem hb
  have lb := own_live P.kept hm
  have r := Ag.ranges Q.ranges (Buf.ag (b := ⟨a, cp⟩) (z := 16) P.own Q.held hle)
  obtain ⟨r1, r2⟩ := r.2 i hi
  refine ⟨(own_seen H P.kept hm).part (by simp only; omega) (by decide), hm, fun e ↦ ?_, ?_, ?_⟩
  · have h5 := lb.2.2.2.2.2
    simp only at h5
    have := congrArg BitVec.toNat e
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · rw [BitVec.add_zero]; exact .ofNat (wordAt_of_usizeAt r1)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact .ofNat (wordAt_of_usizeAt r2)

/-- **The frame's words that the loops keep**: the runs' end, and the one for `back`'s register. -/
structure Wd (C : Hv) (m0 : MachineData) (e b : BitVec 64) (m : MachineData) : Prop where
  fin : FW m0 m C.oEnd e.toNat
  back : ∀ p ∈ C.back.toList, FW m0 m p.2 b.toNat

omit [Host] in
theorem Wd.keep {C : Hv} {m0 m m' : MachineData} {e b : BitVec 64} {L : List (Nat × Nat)} (h : Wd C m0 e b m) (hf : FrSame m0 L m.dmem m'.dmem) (h1 : clear L C.oEnd 8 = true) (h2 : C.oEnd + 8 ≤ 3072)
    (h3 : ∀ p ∈ C.back.toList, clear L p.2 8 = true ∧ p.2 + 8 ≤ 3072) : Wd C m0 e b m' := ⟨hf.word h1 h2 h.fin, fun p hp ↦ hf.word (h3 p hp).1 (h3 p hp).2 (h.back p hp)⟩

/-- The registers of the second loop as a cut has them. -/
theorem vec_regs {C : Hv} {c : Nat} {e : BitVec 64} {V : Buf} {m : MachineData} (G : Rg C c e V m) {env : Env} (h0' : reg m .rsp = (Sym.ptr 0 8).eval env) (h20 : env.vars 20 = e)
    (h27 : env.vars 27 = V.ptr) (h28 : env.vars 28 = BitVec.ofNat 64 c) (h29 : env.vars 29 = BitVec.ofNat 64 V.cap) : ∀ p ∈ vecR C, reg m p.1 = p.2.eval env := fun p hp ↦ by
  simp only [vecR, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [h0', G.rax.trans h27.symm, G.len.trans h28.symm, G.cap.trans h29.symm, G.fin.trans h20.symm]

set_option maxHeartbeats 2000000 in
/-- **The second loop**: from its head with `i` runs read to the end, with the `Vec` of the kept ones. -/
theorem second (H : Home') (hp : Placed productsCode k) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {t : Nat} (ht : t < 3) {a b : BitVec 64} {cp : Nat} {rs : List (Nat × Nat)}
    (Q : Src hold h0 a cp rs) (h13 : reg h0 .r13 = BitVec.ofNat 64 (2 ^ 59)) (hL : within (hv t).wr L = true) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' V, st'.pc = Host.addrOf (k + (hv t).fin) → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ'' pv sp bytes st'.data → Wd (hv t) m0 (a + BitVec.ofNat 64 (16 * rs.length)) b st'.data →
      En (hv t) (coarsen rs 1).length V st'.data → Vc V (coarsen rs 1) st'.data.dmem → (∀ p ∈ (hv t).back.toList, reg st'.data p.1 = b) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ j i, i + j = rs.length → ∀ st σ' V, st.pc = Host.addrOf (k + (hv t).loop) → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ' pv sp bytes st.data → 0 < V.cap → (V.ptr, 16 * V.cap) ∉ hold → Wd (hv t) m0 (a + BitVec.ofNat 64 (16 * rs.length)) b st.data →
      Rg (hv t) (coarsen (rs.take i) 1).length (a + BitVec.ofNat 64 (16 * rs.length)) V st.data → reg st.data (hv t).next = a + BitVec.ofNat 64 (16 * i) → Vc V (coarsen (rs.take i) 1) st.data.dmem → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  obtain ⟨c1, c9, c2, -, c4, cs, cb⟩ := hv_ok t ht
  have cs := fun {r : Reg64} ↦ List.all_eq_true.mp cs r
  have b0 : ∀ p ∈ (hv t).back.toList, clear [] p.2 8 = true ∧ p.2 + 8 ≤ 3072 := fun p hp ↦ ⟨rfl, (cb p hp).2⟩
  have bg : ∀ p ∈ (hv t).back.toList, clear (hv t).wg p.2 8 = true ∧ p.2 + 8 ≤ 3072 := fun p hp ↦
    ⟨by have := (cb p hp).1; unfold Hv.wr clear at this; unfold clear; rw [List.all_cons, Bool.and_eq_true] at this; exact this.2, (cb p hp).2⟩
  have hLg : within (hv t).wg L = true := by
    have := hL; unfold Hv.wr within at this; unfold within; rw [List.all_cons, Bool.and_eq_true] at this; exact this.2
  have hstay := runs_stay t ht
  simp only [Bool.and_eq_true] at hstay
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, sLoop⟩, sEnd⟩, sPush⟩, sFull⟩, sGrew⟩, -, sStuck⟩ := hstay
  let e := a + BitVec.ofNat 64 (16 * rs.length)
  have vb : ∀ {V : Buf}, 0 < V.cap → V.block 16 = [(V.ptr, 16 * V.cap)] := fun h ↦ by rw [Buf.block, ite_eq_right (by omega)]
  have vmem : ∀ {V : Buf}, 0 < V.cap → (V.ptr, 16 * V.cap) ∈ l1 ++ pv.block 1 ++ (V.block 16 ++ l2) := fun h ↦ List.mem_append_right _ (List.mem_append_left _ (vb h ▸ List.mem_singleton_self _))
  intro j
  induction j with
  | zero =>
    intro i hij st σ' V hpc P hV hn W G hnx X hs
    obtain rfl : i = rs.length := by omega
    rw [List.take_length] at G X
    let vs := gh 0 0 e 1 (0, 0) 0 0 V.ptr (coarsen rs 1).length V.cap 0 0 ++ [b]
    have hrs : (atEnd (hv t)).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
    refine P.want H (psIn g m0) hp (c := (0, 0)) (loop_ok t ht).2 (stay_in sEnd rfl) hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G1 hs1 hlv ↦ ?_, fun st1 G1 hs1 _ ↦ ?_, trivial⟩
    · rcases List.mem_cons.mp hp' with rfl | hp'
      · exact hnx
      · exact vec_regs G ((P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm) rfl rfl rfl rfl p hp'
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hw'
      exact frame_in H hrs (.of (W.back p hp') rfl)
    · simp only [wEnd, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases hp'
    · obtain ⟨P1, q1⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
      exact cont st1 σ' V (G1.stop _ rfl) P1 (W.keep f1 rfl c1 b0) ⟨r1.1, r1.2.1, r1.2.2.1⟩ (X.keep fun i hi ↦ q1 _ (P.kept.own_stk H (vmem hV) (inRange_lt' hi)) fun h ↦ absurd rfl h) (fun p hp' ↦ mem_of_allOf r1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp', rfl⟩))) hs1
    · have := G1.conds.1
      exact absurd (this.symm.trans ((eq_dec _ _).trans (decide_eq_true rfl))) (by decide)
  | succ j ih =>
    intro i hij st σ' V hpc P hV hn W G hnx X hs
    have hi : i < rs.length := by omega
    obtain ⟨s1, -, hne, b1, b2⟩ := src_at H Q P hi
    have hsm := Q.small _ (List.getElem_mem hi)
    have hbd := up_lt hsm.1 hsm.2 (by decide : 1 ≤ 62)
    have hnext : coarsen (rs.take (i + 1)) 1 = coarsen (rs.take i) 1 ++ if (up 1 rs[i]).1 < (up 1 rs[i]).2 then [up 1 rs[i]] else [] := by rw [List.take_succ_eq_append_getElem hi, coarsen_append]
    have hk0 : (coarsen (rs.take i) 1).length ≤ i := (coarsen_length _ _).trans (List.length_take_le _ _)
    have hq : a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 (16 * (i + 1)) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (fun n ↦ a + BitVec.ofNat 64 n) (by omega)
    generalize hxs : coarsen (rs.take i) 1 = xs at *
    let c := xs.length
    -- once the run is stored
    have keep : ∀ {st1 st2 : MachineState} {σ2 : RtState} {V : Buf}, 0 < V.cap → (V.ptr, 16 * V.cap) ∉ hold → c < V.cap → (up 1 rs[i]).1 < (up 1 rs[i]).2 → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ2 pv sp bytes st1.data → Vc V xs st1.data.dmem →
        st2.pc = Host.addrOf (k + (hv t).loop) → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ2 pv sp bytes st2.data → Wd (hv t) m0 e b st2.data → Rg (hv t) (c + 1) e V st2.data → reg st2.data (hv t).next = a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 →
        (∀ q, ¬ scratchRet m0 S q → ¬ InRange (V.ptr + BitVec.ofNat 64 (16 * c)) 16 q → st2.data.dmem.get? q = st1.data.dmem.get? q) → WordAt st2.data.dmem (V.ptr + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 0) 8 (up 1 rs[i]).1 →
        WordAt st2.data.dmem (V.ptr + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 8) 8 (up 1 rs[i]).2 → Reaches s0 st2 → Eventually (step1 Host.exe) R st2 := by
      intro st1 st2 σ2 V hV hn hroom hlt P1 X1 hpc2 P2 W2 G2 hnx2 same w0 w1 hs2
      have lb := own_live P1.kept (vmem hV)
      have sl : Seen S m0 st1.data.dmem (V.ptr + BitVec.ofNat 64 (16 * c), 16) := (own_seen H P1.kept (vmem hV)).part (o := 16 * c) (k := 16) (by simp only; omega) (by decide)
      have h5 := lb.2.2.2.2.2
      simp only at h5
      have es : coarsen (rs.take (i + 1)) 1 = xs ++ [up 1 rs[i]] := by rw [hnext, ite_eq_left hlt]
      refine ih (i + 1) (by omega) st2 σ2 V hpc2 P2 hV hn W2 ?_ (hnx2.trans hq) ?_ hs2
      · rw [es, List.length_append, List.length_singleton]; exact G2
      · rw [es]
        refine ⟨ranges_append (Ag.ranges X1.ranges fun u hu ↦ same _ (P1.kept.own_stk H (vmem hV) (inRange_lt' (by simp only; omega))) fun hx ↦ ?_) (by unfold NoWrap; omega) (ProverAsm.Bus.X64.usizeAt_of_wordAt ?_ hbd.1) (ProverAsm.Bus.X64.usizeAt_of_wordAt ?_ hbd.2),
          by rw [List.length_append, List.length_singleton]; exact hroom, X1.ne, X1.aligned⟩
        · have h6 := (inRange_iff sl.noWrap).mp hx
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h6
          omega
        · rw [BitVec.add_zero] at w0; exact w0
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at w1; exact w1
    let q := a + BitVec.ofNat 64 (16 * i)
    let vs := gh q 0 e 1 rs[i] 0 0 V.ptr c V.cap 0 0
    have hrs : (atLoop (hv t)).regions (ghosts m0 vs) = frameReg m0 :: [(q, 16)] := rfl
    have bq : ((atLoop (hv t)).envAt k (ghosts m0 vs) st.data).base 1 = q := base_at (i := 0) hrs rfl
    refine P.want H (psIn g m0) hp (c := (0, 0)) (loop_ok t ht).1 (stay_in sLoop rfl) hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s1) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G1 hs1 _ ↦ ?_, fun st1 G1 hs1 hlv ↦ ?_, fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
    · rcases List.mem_cons.mp hp' with rfl | hp'
      · exact hnx.trans (bq.symm.trans (BitVec.add_zero _).symm)
      · exact vec_regs G ((P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm) rfl rfl rfl rfl p hp'
    · rcases List.mem_cons.mp hw' with rfl | hw'
      · rw [bq]; exact b1
      rcases List.mem_cons.mp hw' with rfl | hw'
      · rw [bq]; exact b2
      · cases hw'
    · simp only [wLoop, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> cases hp'
    · have h1 := (eq_dec _ _).symm.trans G1.conds.1
      refine absurd (of_decide_eq_true h1) ?_
      show ¬ Env.base _ 1 + BitVec.ofInt 64 0 = e
      rw [bq, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hne
    · -- the run is empty at the step's level
      have hsk := (skip_eval (env := (atLoop (hv t)).envAt k (ghosts m0 vs) st.data) hsm.1 hsm.2 rfl rfl).symm.trans G1.conds.1
      have hlt : ¬ (up 1 rs[i]).1 < (up 1 rs[i]).2 := fun h ↦ by rw [decide_eq_true h] at hsk; exact absurd hsk (by decide)
      obtain ⟨P1, q1⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
      have es : coarsen (rs.take (i + 1)) 1 = xs := by rw [hnext, ite_eq_right hlt, List.append_nil]
      refine ih (i + 1) (by omega) st1 σ' V (G1.stop _ rfl) P1 hV hn (W.keep f1 rfl c1 b0) ?_ (r1.1.trans ?_) ?_ hs1
      · rw [es]
        exact ⟨⟨r1.2.1, r1.2.2.1, r1.2.2.2.1⟩, r1.2.2.2.2.1⟩
      · show Env.base _ 1 + BitVec.ofInt 64 16 = _
        rw [bq]; exact hq
      · rw [es]
        exact X.keep fun u hu ↦ q1 _ (P.kept.own_stk H (vmem hV) (inRange_lt' hu)) fun h ↦ absurd rfl h
    · -- the run is kept
      have hsk := (skip_eval (env := (atLoop (hv t)).envAt k (ghosts m0 vs) st.data) hsm.1 hsm.2 rfl rfl).symm.trans G1.conds.1
      have hlt : (up 1 rs[i]).1 < (up 1 rs[i]).2 := by
        by_contra h
        rw [decide_eq_false h] at hsk; exact absurd hsk (by decide)
      obtain ⟨P1, q1⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
      have g1 : reg st1.data (hv t).after = q + BitVec.ofNat 64 16 := r1.1.trans (by show Env.base _ 1 + BitVec.ofInt 64 16 = _; rw [bq]; rfl)
      have g2 : reg st1.data (hv t).lo = BitVec.ofNat 64 (up 1 rs[i]).1 := r1.2.1.trans (lo_eval (by omega) rfl)
      have g3 : reg st1.data (hv t).hi = BitVec.ofNat 64 (up 1 rs[i]).2 := r1.2.2.1.trans (hi_eval hsm.2 rfl)
      have G' : Rg (hv t) c e V st1.data := ⟨⟨r1.2.2.2.1, r1.2.2.2.2.1, r1.2.2.2.2.2.1⟩, r1.2.2.2.2.2.2.1⟩
      have W1 := W.keep f1 rfl c1 b0
      have X1 := X.keep fun u hu ↦ q1 _ (P.kept.own_stk H (vmem hV) (inRange_lt' hu)) fun h ↦ absurd rfl h
      have hpc1 := G1.stop _ rfl
      -- the place for the run in a `Vec` with room
      have slot : ∀ {m : MachineData} {σ2 : RtState} {V : Buf}, 0 < V.cap → c < V.cap → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ2 pv sp bytes m →
          Seen S m0 m.dmem (V.ptr + BitVec.ofNat 64 (16 * c), 16) ∧ ∀ q, InRange (V.ptr + BitVec.ofNat 64 (16 * c)) 16 q → InRange V.ptr (16 * V.cap) q := fun {m σ2 V} hV hc P ↦ by
        have s2 : Seen S m0 m.dmem (V.ptr + BitVec.ofNat 64 (16 * c), 16) := (own_seen H P.kept (vmem hV)).part (o := 16 * c) (k := 16) (by simp only; omega) (by decide)
        have h5 := (own_live P.kept (vmem hV)).2.2.2.2.2
        simp only at h5
        refine ⟨s2, fun q hq ↦ ?_⟩
        have h6 := (inRange_iff s2.noWrap).mp hq
        rw [toNat_add_ofNat _ _ (by omega)] at h6
        exact (inRange_iff (own_live P.kept (vmem hV)).2.1).mpr (by simp only; omega)
      by_cases hfull : c = V.cap
      · -- the `Vec` is full
        have hc57 : c ≤ 2 ^ 57 := by have := Q.few; omega
        let vs2 := gh 0 0 e 0 (0, 0) 0 (q + BitVec.ofNat 64 16) V.ptr c 0 (up 1 rs[i]).1 (up 1 rs[i]).2
        have hrs2 : (atFull (hv t)).regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
        obtain ⟨ce, oe⟩ := cap_eval (env := (atFull (hv t)).envAt k (ghosts m0 vs2) st1.data) (c := c) (by omega) hc57 rfl (P1.r13.trans h13)
        refine P1.want H (psIn g m0) hp (c := (0, 0)) (push_ok t ht).2 (stay_in sFull hLg) hrs2 (fun _ h ↦ by cases h) .nil hpc1 (fun p hp' ↦ ?_) (fun _ h ↦ by cases h)
          (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) hs1
          ⟨fun st2 G2 _ _ ↦ ?_, fun st2 G2 _ _ ↦ ?_, fun st2 G2 _ _ ↦ ?_, fun st2 G2 hs2 hlv2 ↦ ?_, trivial⟩
        · simp only [atFull, List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [g1, g2, g3, (P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm, G'.rax, G'.len, G'.cap.trans (congrArg _ hfull.symm), G'.fin]
        · simp only [wFull, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> cases hp'
        · have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 c)) = true := G2.conds.1
          rw [eq_dec, decide_eq_true rfl] at h1
          exact absurd h1 (by decide)
        · exact absurd (oe.symm.trans G2.conds.1) (by decide)
        · have h1 := (zero_eval (env := (atFull (hv t)).envAt k (ghosts m0 vs2) st1.data) (x := .var 28)).symm.trans G2.conds.1
          have h2 := congrArg BitVec.toNat (show BitVec.ofNat 64 c = 0 from of_decide_eq_true h1)
          rw [ofNat_word (by omega)] at h2
          exact absurd h2 (by simp; omega)
        · obtain ⟨P2, q2⟩ := hlv2 rfl
          obtain ⟨-, f2, -, r2, w2, -⟩ := G2.live rfl
          let nc := if 2 * c < 5 then 4 else 2 * c
          have hnc : c < nc ∧ nc ≤ 2 ^ 58 := by
            have h0 : 0 < c := by omega
            simp only [nc]; split <;> omega
          have e16 : ((Sym.bin .shl .W64 capS (.lit 4)).eval ((atFull (hv t)).envAt k (ghosts m0 vs2) st1.data)).toNat = 16 * nc := by
            show (BinOp.shl.apply .W64 (capS.eval _) (BitVec.ofNat 64 4)).toNat = _
            rw [ce, shl4, ofNat_word (by omega)]
          have c16 : ((Sym.bin .shl .W64 (.var 28) (.lit 4)).eval ((atFull (hv t)).envAt k (ghosts m0 vs2) st1.data)).toNat = 16 * c := by
            show (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4)).toNat = _
            rw [shl4, ofNat_word (by omega)]
          have hst := G2.stop _ rfl
          have X2 := X1.keep fun u hu ↦ q2 _ (P1.kept.own_stk H (vmem hV) (inRange_lt' hu)) fun h ↦ absurd rfl h
          have W2 := W1.keep f2 c2 c1 bg
          have hret := ((run_calls t ht).2)
          have hold2 : ∀ b ∈ hold, b ∈ l1 ++ l2 := fun b hb ↦ (List.mem_append.mp (P.sub b hb)).elim (List.mem_append_left _) fun h ↦ (List.mem_append.mp h).elim (fun h ↦ absurd (List.mem_singleton.mp (vb hV ▸ h) ▸ hb) hn) (List.mem_append_right _)
          refine Path.regrow H (psIn g m0) hre hre' hSr hop (c := (V.ptr, 16 * V.cap)) hn (by rw [vb hV] at P2; exact P2) (n := 16 * nc) hst.1 r2.1 ?_ (by omega) hs2 (fun st3 σ3 hx why P3 ha ↦ ?_) fun st3 σ3 hx hal hby P3 ha ↦ ?_
          · exact .inr ⟨rfl, (congrArg BitVec.toNat r2.2.2.2.2.2.1).trans (c16.trans (by rw [hfull])), (congrArg BitVec.toNat r2.2.2.2.2.2.2.1).trans rfl, (congrArg BitVec.toNat r2.2.2.2.2.2.2.2.1).trans e16⟩
          · exact refused (c := st2) H hp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (grew_ok t ht).2 sStuck rfl rfl rfl rfl rfl (.head _) P3 (ha.pc.trans hst.2) hx why ha.answered c4 hst.2 hret rfl stop
          · -- the new `Vec`
            let V' : Buf := ⟨reg st3.data .rax, nc⟩
            have hV' : 0 < V'.cap := by show 0 < nc; omega
            have P3' : Path' L hold h0 lines (depth m0) l1 (V'.block 16 ++ l2) σ3 pv sp bytes st3.data := by rw [vb hV']; exact P3
            have nd := own_nodup P3.kept
            have hn' : (V'.ptr, 16 * V'.cap) ∉ hold := fun h ↦ by
              have h2 := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp nd)).1
              exact h2 ((List.mem_append.mp (hold2 _ h)).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))
            have hw3 := (own_live P3'.kept (vmem hV')).2.2.2.2.2
            simp only at hw3
            have X3 : Vc V' xs st3.data.dmem := ⟨ranges_copied X2.ranges hby (by show 16 * c ≤ min (16 * V.cap) (16 * nc); omega) (by unfold NoWrap; have : V'.cap = nc := rfl; show _ + 16 * c ≤ _; omega), by show c ≤ nc; omega, hx, hal⟩
            have W3 := W2.keep ha.frame rfl c1 b0
            obtain ⟨s3, in3⟩ := slot hV' hnc.1 P3'
            let sl := V'.ptr + BitVec.ofNat 64 (16 * c)
            let vs3 := gh sl 0 e 1 (0, 0) 0 (q + BitVec.ofNat 64 16) V'.ptr c nc (up 1 rs[i]).1 (up 1 rs[i]).2
            have hrs3 : (atGrew (hv t)).regions (ghosts m0 vs3) = frameReg m0 :: [(sl, 16)] := rfl
            have bs : ((atGrew (hv t)).envAt k (ghosts m0 vs3) st3.data).base 1 = sl := base_at (i := 0) hrs3 rfl
            have stay : (stayR (hv t)).2.eval ((atFull (hv t)).envAt k (ghosts m0 vs2) st1.data) = (stayR (hv t)).2.eval ((atGrew (hv t)).envAt k (ghosts m0 vs3) st3.data) := by unfold stayR; split <;> rfl
            have lost : (lostV (hv t)).eval ((atFull (hv t)).envAt k (ghosts m0 vs2) st1.data) = (lostV (hv t)).eval ((atGrew (hv t)).envAt k (ghosts m0 vs3) st3.data) := by unfold lostV; split <;> rfl
            refine P3'.want H (psIn g m0) hp (c := (V'.ptr, 16 * V'.cap)) (grew_ok t ht).1 (stay_in sGrew rfl) hrs3 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s3) (List.pairwise_singleton _ _) (ha.pc.trans hst.2) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
              (fun _ h ↦ by cases h) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨List.mem_append_right _ (List.mem_append_left _ (vb hV' ▸ List.mem_singleton_self _)), hn'⟩) (fun w hw p hp' b' n' hb' ↦ ?_) ha.reach
              ⟨fun st4 G4 _ _ ↦ ?_, fun st4 G4 hs4 hlv4 ↦ ?_, trivial⟩
            · simp only [atGrew, List.mem_cons, List.not_mem_nil, or_false] at hp'
              rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
              exacts [rfl, (P3.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs3 0).symm, ((ha.regs _ (cs (by simp))).trans r2.2.1).trans stay, (ha.regs _ (cs (by simp))).trans r2.2.2.1, (ha.regs _ (cs (by simp))).trans r2.2.2.2.1, ((ha.regs _ (cs (by simp))).trans r2.2.2.2.2.1).trans ce]
            · rcases List.mem_cons.mp hw' with rfl | hw'
              · exact frame_in H hrs3 (.of (ha.frame.word rfl c9 w2.1) (congrArg BitVec.toNat lost.symm))
              · rw [List.mem_singleton.mp hw']
                exact frame_in H hrs3 (.of W3.fin rfl)
            · rw [List.mem_singleton.mp hp']
              show BinOp.add.apply .W64 V'.ptr (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4)) = Env.base _ 1 + BitVec.ofInt 64 0
              rw [bs, shl4, add64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            · have : p = (1, 0, 16) := by
                simp only [wGrew, List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                exacts [(by cases hp'), List.mem_singleton.mp hp']
              subst this
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (sl, 16) = some (b', n') from hb'))
              exact in3
            · have h1 := (zero_eval (env := (atGrew (hv t)).envAt k (ghosts m0 vs3) st3.data) (x := .var 27)).symm.trans G4.conds.1
              exact absurd (of_decide_eq_true h1) hx
            · obtain ⟨P4, -⟩ := hlv4 rfl
              obtain ⟨-, f4, q4, r4, -, w4⟩ := G4.live rfl
              refine keep hV' hn' hnc.1 hlt P3' X3 (G4.stop _ rfl) P4 (W3.keep f4 rfl c1 b0) ⟨⟨r4.2.1, r4.2.2.1.trans ?_, r4.2.2.2.1⟩, r4.2.2.2.2.1⟩ r4.1
                (fun u hu hx' ↦ q4 u hu fun p hp' b n' hb hx2 ↦ ?_) (word_nat hbd.1 (w4.1 sl 16 rfl)) (word_nat hbd.2 (w4.2.1 sl 16 rfl)) hs4
              · show BinOp.add.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = _
                rw [add64, ← BitVec.ofNat_add]
              · rw [List.mem_singleton.mp hp'] at hb hx2
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (sl, 16) = some (b, n') from hb))
                exact hx' ((inRange_iff s3.noWrap).mpr (by simp only at hx2 ⊢; omega))
      · -- the `Vec` has room
        have hroom : c < V.cap := Nat.lt_of_le_of_ne X.le hfull
        have hcap : V.cap < 2 ^ 63 := by have := (own_live P1.kept (vmem hV)).2.2.2.1; simp only at this; omega
        obtain ⟨s3, in3⟩ := slot hV hroom P1
        let sl := V.ptr + BitVec.ofNat 64 (16 * c)
        let vs3 := gh sl 0 e 1 (0, 0) 0 (q + BitVec.ofNat 64 16) V.ptr c V.cap (up 1 rs[i]).1 (up 1 rs[i]).2
        have hrs3 : (atPush (hv t)).regions (ghosts m0 vs3) = frameReg m0 :: [(sl, 16)] := rfl
        have bs : ((atPush (hv t)).envAt k (ghosts m0 vs3) st1.data).base 1 = sl := base_at (i := 0) hrs3 rfl
        refine P1.want H (psIn g m0) hp (c := (V.ptr, 16 * V.cap)) (push_ok t ht).1 (stay_in sPush rfl) hrs3 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s3) (List.pairwise_singleton _ _) hpc1 (fun p hp' ↦ ?_) (fun _ h ↦ by cases h)
          (fun _ h ↦ by cases h) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨List.mem_append_right _ (List.mem_append_left _ (vb hV ▸ List.mem_singleton_self _)), hn⟩) (fun w hw p hp' b' n' hb' ↦ ?_) hs1
          ⟨fun st4 G4 hs4 hlv4 ↦ ?_, fun st4 G4 _ _ ↦ ?_, trivial⟩
        · rcases List.mem_append.mp hp' with hp' | hp'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl | rfl
            exacts [g1, g2, g3]
          · exact vec_regs G' ((P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs3 0).symm) rfl rfl rfl rfl p hp'
        · rw [List.mem_singleton.mp hp']
          show BinOp.add.apply .W64 V.ptr (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4)) = Env.base _ 1 + BitVec.ofInt 64 0
          rw [bs, shl4, add64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        · have : p = (1, 0, 16) := by
            simp only [wPush, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            exacts [List.mem_singleton.mp hp', (by cases hp')]
          subst this
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (sl, 16) = some (b', n') from hb'))
          exact in3
        · obtain ⟨P4, -⟩ := hlv4 rfl
          obtain ⟨-, f4, q4, r4, -, w4⟩ := G4.live rfl
          refine keep hV hn hroom hlt P1 X1 (G4.stop _ rfl) P4 (W1.keep f4 rfl c1 b0) ⟨⟨r4.2.1, r4.2.2.1.trans ?_, r4.2.2.2.1⟩, r4.2.2.2.2.1⟩ r4.1
            (fun u hu hx' ↦ q4 u hu fun p hp' b n' hb hx2 ↦ ?_) (word_nat hbd.1 (w4.1 sl 16 rfl)) (word_nat hbd.2 (w4.2.1 sl 16 rfl)) hs4
          · show BinOp.add.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = _
            rw [add64, ← BitVec.ofNat_add]
          · rw [List.mem_singleton.mp hp'] at hb hx2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (sl, 16) = some (b, n') from hb))
            exact hx' ((inRange_iff s3.noWrap).mpr (by simp only at hx2 ⊢; omega))
        · have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 V.cap)) = false := G4.conds.1
          rw [eq_dec, decide_eq_false (fun h ↦ hfull (by have := congrArg BitVec.toNat h; rwa [ofNat_word (by omega), ofNat_word (by omega)] at this))] at h1
          exact absurd h1 (by decide)

set_option maxHeartbeats 2000000 in
/-- **The loops over a tree's runs**: from the head with `i` runs read, of which none was kept, to the `Vec` of those that are kept. -/
theorem first (H : Home') (hp : Placed productsCode k) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {t : Nat} (ht : t < 3) {a b : BitVec 64} {cp : Nat}
    {rs : List (Nat × Nat)} (Q : Src hold h0 a cp rs) (h13 : reg h0 .r13 = BitVec.ofNat 64 (2 ^ 59)) (hL : within (hv t).wr L = true) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' V, st'.pc = Host.addrOf (k + (hv t).fin) → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ'' pv sp bytes st'.data → 
      reg st'.data .rax = V.ptr → reg st'.data (hv t).len = BitVec.ofNat 64 (coarsen rs 1).length → reg st'.data .rsi = BitVec.ofNat 64 V.cap → Vc V (coarsen rs 1) st'.data.dmem → (∀ p ∈ (hv t).back.toList, reg st'.data p.1 = b) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ j i, i + j = rs.length → coarsen (rs.take i) 1 = [] → ∀ st σ', st.pc = Host.addrOf (k + (hv t).head) → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data → (∀ p ∈ (hv t).back.toList, FW m0 st.data p.2 b.toNat ∧ reg st.data p.1 = b) →
      reg st.data (hv t).at1 = a + BitVec.ofNat 64 (16 * i) → reg st.data (hv t).left = BitVec.ofNat 64 (16 * j) → reg st.data (hv t).end1 = a + BitVec.ofNat 64 (16 * rs.length) → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  obtain ⟨c1, -, c2, c3, -, cs, cb⟩ := hv_ok t ht
  have cs := fun {r : Reg64} ↦ List.all_eq_true.mp cs r
  have b0 : ∀ p ∈ (hv t).back.toList, clear [] p.2 8 = true ∧ p.2 + 8 ≤ 3072 := fun p hp ↦ ⟨rfl, (cb p hp).2⟩
  have be : ∀ p ∈ (hv t).back.toList, clear [((hv t).oEnd, (hv t).oEnd + 8)] p.2 8 = true ∧ p.2 + 8 ≤ 3072 := fun p hp ↦
    ⟨by have := (cb p hp).1; unfold Hv.wr clear at this; unfold clear; rw [List.all_cons, Bool.and_eq_true] at this; rw [List.all_cons, this.1]; rfl, (cb p hp).2⟩
  have hLe : within [((hv t).oEnd, (hv t).oEnd + 8)] L = true := by
    have := hL; unfold Hv.wr within at this; unfold within; rw [List.all_cons, Bool.and_eq_true] at this; rw [List.all_cons, this.1]; rfl
  have hstay := runs_stay t ht
  simp only [Bool.and_eq_true] at hstay
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sRun, sNone⟩, sOk⟩, -⟩, -⟩, -⟩, -⟩, -⟩, sNull, -⟩ := hstay
  let e := a + BitVec.ofNat 64 (16 * rs.length)
  have kb : ∀ {st' : MachineState} {A : Cut2} {gs : Nat → BitVec 64} {m : MachineData} {l : List (Reg64 × Sym)}, AllOf (fun p ↦ reg st'.data p.1 = p.2.eval (A.envAt k gs m)) l → (∀ p ∈ backK (hv t), p ∈ l) →
      ∀ p ∈ (hv t).back.toList, reg st'.data p.1 = reg m p.1 := fun {st' A gs m l} h h1 p hp' ↦ mem_of_allOf h (h1 _ (List.mem_map.mpr ⟨p, hp', rfl⟩))
  intro j
  induction j with
  | zero =>
    intro i hij h0' st σ' hpc P W hcx hax hdx hs
    obtain rfl : i = rs.length := by omega
    rw [List.take_length] at h0'
    let vs := gh 0 0 e 1 (0, 0) 0 0 0 0 0 0 0
    have hrs : (atNone (hv t)).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
    refine P.want H (psIn g m0) hp (c := (0, 0)) (run_ok t ht).2 (stay_in sNone rfl) hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs ⟨fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
    · simp only [atNone, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hax]
    · obtain ⟨P1, -⟩ := hlv rfl
      obtain ⟨-, -, -, r1, -, -⟩ := G1.live rfl
      have rf : ∀ x ∈ finR (hv t) (.lit 8) (.lit 0) (.lit 0), reg st1.data x.1 = x.2.eval ((atNone (hv t)).envAt k (ghosts m0 vs) st.data) := fun x hx ↦ mem_of_allOf r1 (List.mem_append_left _ hx)
      refine cont st1 σ' ⟨8, 0⟩ (G1.stop _ rfl) P1 (rf _ (.head _)) ?_ (rf _ (.tail _ (.tail _ (.head _)))) ?_ (fun p hp' ↦ (kb r1 (fun _ h ↦ List.mem_append_right _ h) p hp').trans (W p hp').2) hs1
      · rw [h0']; exact rf _ (.tail _ (.head _))
      · rw [h0']
        exact ⟨⟨by unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, Nat.le_refl 0, by decide, by decide⟩
  | succ j ih =>
    intro i hij h0' st σ' hpc P W hcx hax hdx hs
    have hi : i < rs.length := by omega
    have few := Q.few
    obtain ⟨s1, bm, -, b1, b2⟩ := src_at H Q P hi
    have hsm := Q.small _ (List.getElem_mem hi)
    have hbd := up_lt hsm.1 hsm.2 (by decide : 1 ≤ 62)
    have hnext : coarsen (rs.take (i + 1)) 1 = if (up 1 rs[i]).1 < (up 1 rs[i]).2 then [up 1 rs[i]] else [] := by rw [List.take_succ_eq_append_getElem hi, coarsen_append, h0', List.nil_append]
    have hq : a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 (16 * (i + 1)) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (fun n ↦ a + BitVec.ofNat 64 n) (by omega)
    have hsy : "malloc" ∈ runtimeSyms := by decide +kernel
    let q := a + BitVec.ofNat 64 (16 * i)
    let vs := gh q (gotAddr "malloc") e 1 rs[i] (16 * (j + 1)) 0 0 0 0 0 0
    have hrs : (atRun (hv t)).regions (ghosts m0 vs) = frameReg m0 :: [(q, 16), (gotAddr "malloc", 8)] := rfl
    have bq : ((atRun (hv t)).envAt k (ghosts m0 vs) st.data).base 1 = q := base_at (i := 0) hrs rfl
    have bg : ((atRun (hv t)).envAt k (ghosts m0 vs) st.data).base 2 = gotAddr "malloc" := base_at (i := 1) hrs rfl
    have got := got_seen H P.kept hsy
    have inq : ∀ u, InRange q 16 u → InRange a (16 * cp) u := fun u hu ↦ by
      have lb := own_live P.kept bm
      have h7 := Q.le
      have h5 := lb.2.2.2.2.2
      simp only at h5
      have h6 := (inRange_iff s1.noWrap).mp hu
      rw [toNat_add_ofNat _ _ (by omega)] at h6
      exact (inRange_iff lb.2.1).mpr (by simp only; omega)
    refine P.want H (psIn g m0) hp (c := (0, 0)) (run_ok t ht).1 (stay_in sRun hLe) hrs (fun r hr ↦ ?_) (List.pairwise_pair.mpr (Fragment.apart_of_disjoint (Nat.succ_pos 15) (Nat.succ_pos 7) s1.noWrap got.noWrap fun u h1 h2 ↦ ?_)) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_)
      (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact bg) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G1 hs1 _ ↦ ?_, fun st1 G1 hs1 hlv ↦ ?_, fun st1 G1 hs1 hlv ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [s1, got]
    · have h3 : (u - gotAddr "malloc").toNat < 8 := h2
      exact P.kept.run.1.2.2.2.1 _ (P.kept.own.live _ bm) "malloc" hsy _ h3 (by rw [eq_add_off]; exact inq u h1)
    · simp only [atRun, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hcx.trans (bq.symm.trans (BitVec.add_zero _).symm), hax, hdx]
    · simp only [atRun, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · rw [bq]; exact b1
      · rw [bq]; exact b2
      · rw [bg, BitVec.add_zero]; exact got_label P.kept hsy
    · simp only [wRun, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> cases hp'
    · have h1 := (zero_eval (env := (atRun (hv t)).envAt k (ghosts m0 vs) st.data) (x := .var 25)).symm.trans G1.conds.1
      have h2 := congrArg BitVec.toNat (show BitVec.ofNat 64 (16 * (j + 1)) = 0 from of_decide_eq_true h1)
      rw [ofNat_word (by omega)] at h2
      exact absurd h2 (by simp)
    · have hsk := (skip_eval (env := (atRun (hv t)).envAt k (ghosts m0 vs) st.data) hsm.1 hsm.2 rfl rfl).symm.trans G1.conds.1
      have hlt : ¬ (up 1 rs[i]).1 < (up 1 rs[i]).2 := fun h ↦ by rw [decide_eq_true h] at hsk; exact absurd hsk (by decide)
      obtain ⟨P1, -⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, -, -⟩ := G1.live rfl
      refine ih (i + 1) (by omega) (by rw [hnext, ite_eq_right hlt]) st1 σ' (G1.stop _ rfl) P1 (fun p hp' ↦ ⟨f1.word (b0 p hp').1 (b0 p hp').2 (W p hp').1, (kb r1 (fun _ h ↦ List.mem_append_right _ h) p hp').trans (W p hp').2⟩)
        (r1.1.trans ?_) (r1.2.1.trans ?_) r1.2.2.1 hs1
      · show Env.base _ 1 + BitVec.ofInt 64 16 = _
        rw [bq]; exact hq
      · show BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551600) (BitVec.ofNat 64 (16 * (j + 1))) = _
        rw [add64, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofNat 64 18446744073709551600 = 0#64 by decide, BitVec.add_zero]
    · have hsk := (skip_eval (env := (atRun (hv t)).envAt k (ghosts m0 vs) st.data) hsm.1 hsm.2 rfl rfl).symm.trans G1.conds.1
      have hlt : (up 1 rs[i]).1 < (up 1 rs[i]).2 := by
        by_contra h
        rw [decide_eq_false h] at hsk; exact absurd hsk (by decide)
      obtain ⟨P1, -⟩ := hlv rfl
      obtain ⟨-, f1, -, r1, w1, -⟩ := G1.live rfl
      have W1 : Wd (hv t) m0 e b st1.data := ⟨w1.1, fun p hp' ↦ f1.word (be p hp').1 (be p hp').2 (W p hp').1⟩
      have hst := G1.stop _ rfl
      refine Path.malloc H (psIn g m0) hmal hSr hop P1 hst.1 (n := 64) (by rw [r1.1]; rfl) (by decide) hs1 fun st2 σ2 l2' hc P2 ha ↦ ?_
      rcases hc with ⟨hx, rfl, why⟩ | ⟨hx, hal, rfl⟩
      · exact refused (c := st1) H hp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (first_ok t ht).2 sNull rfl rfl rfl rfl rfl (.head _) P2 (ha.pc.trans hst.2) hx why ha.answered c3 hst.2 (run_calls t ht).1 rfl stop
      · let V : Buf := ⟨reg st2.data .rax, 4⟩
        have vb : V.block 16 = [(V.ptr, 64)] := rfl
        have vm : (V.ptr, 64) ∈ l1 ++ pv.block 1 ++ (V.block 16 ++ l2) := List.mem_append_right _ (.head _)
        have hn' : (V.ptr, 64) ∉ hold := fun h ↦ by
          have h2 := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp (own_nodup P2.kept))).1
          exact h2 ((List.mem_append.mp (P1.sub _ h)).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))
        have s3 := own_seen H P2.kept vm
        let vs3 := gh V.ptr 0 e 1 (0, 0) 0 (q + BitVec.ofNat 64 16) 0 0 0 (up 1 rs[i]).1 (up 1 rs[i]).2
        have hrs3 : (atOk (hv t)).regions (ghosts m0 vs3) = frameReg m0 :: [(V.ptr, 64)] := rfl
        have bs : ((atOk (hv t)).envAt k (ghosts m0 vs3) st2.data).base 1 = V.ptr := base_at (i := 0) hrs3 rfl
        have W2 := W1.keep ha.frame rfl c1 b0
        have p0 : (Sym.ptr 1 0).eval ((atOk (hv t)).envAt k (ghosts m0 vs3) st2.data) = V.ptr := by
          show Env.base _ 1 + BitVec.ofInt 64 0 = _
          rw [bs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        refine P2.want H (psIn g m0) hp (c := (V.ptr, 64)) (first_ok t ht).1 (stay_in sOk rfl) hrs3 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s3) (List.pairwise_singleton _ _) (ha.pc.trans hst.2) (fun p hp' ↦ ?_) (fun w hw' ↦ by rw [List.mem_singleton.mp hw']; exact frame_in H hrs3 (.of W2.fin rfl))
          (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨List.mem_append_right _ (.head _), hn'⟩) (fun w hw p hp' b' n' hb' ↦ ?_) ha.reach ⟨fun st4 G4 _ _ ↦ ?_, fun st4 G4 hs4 hlv4 ↦ ?_, trivial⟩
        · simp only [atOk, List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl | rfl | rfl | rfl
          · exact (P2.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs3 0).symm
          · exact p0.symm
          · exact ((ha.regs _ (cs (by simp))).trans r1.2.1).trans (lo_eval (by omega) rfl)
          · exact ((ha.regs _ (cs (by simp))).trans r1.2.2.1).trans (hi_eval hsm.2 rfl)
          · exact ((ha.regs _ (cs (by simp))).trans r1.2.2.2.1).trans (by show Env.base _ 1 + BitVec.ofInt 64 16 = _; rw [bq]; rfl)
        · have : p = (1, 0, 16) := by
            simp only [wOk, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            exacts [(by cases hp'), List.mem_singleton.mp hp']
          subst this
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (V.ptr, 64) = some (b', n') from hb'))
          exact fun _ h ↦ h
        · have h1 := (zero_eval (env := (atOk (hv t)).envAt k (ghosts m0 vs3) st2.data) (x := .ptr 1 0)).symm.trans G4.conds.1
          exact absurd (p0.symm.trans (of_decide_eq_true h1)) hx
        · obtain ⟨P4, -⟩ := hlv4 rfl
          obtain ⟨-, f4, -, r4, -, w4⟩ := G4.live rfl
          have es : coarsen (rs.take (i + 1)) 1 = [up 1 rs[i]] := by rw [hnext, ite_eq_left hlt]
          have hw := (own_live P2.kept vm).2.1
          refine second H hp hre hre' hSr hop ht Q h13 hL stop (fun st5 σ5 V5 p5 P5 _ G5 X5 B5 s5 ↦ cont st5 σ5 V5 p5 P5 G5.rax G5.len G5.cap X5 B5 s5) j (i + 1) (by omega) st4 σ2 V (G4.stop _ rfl) P4 (Nat.succ_pos 3) hn' (W2.keep f4 rfl c1 b0) ?_ (r4.1.trans hq) ?_ hs4
          · rw [es]
            exact ⟨⟨r4.2.1.trans p0, r4.2.2.1, r4.2.2.2.1⟩, r4.2.2.2.2.1⟩
          · rw [es]
            have w0 := w4.1 V.ptr 64 rfl
            rw [BitVec.add_zero] at w0
            refine ⟨⟨by unfold NoWrap at hw ⊢; simp only at hw; show _ + 16 * 1 ≤ _; omega, fun u hu ↦ ?_⟩, (by decide : 1 ≤ 4), hx, hal 3 (by decide) (by decide)⟩
            obtain rfl : u = 0 := by simpa using hu
            refine ⟨?_, ProverAsm.Bus.X64.usizeAt_of_wordAt (word_nat hbd.2 (w4.2.1 V.ptr 64 rfl)) hbd.2⟩
            show UsizeAt _ (V.ptr + BitVec.ofNat 64 0) _
            rw [BitVec.add_zero]
            exact ProverAsm.Bus.X64.usizeAt_of_wordAt (word_nat hbd.1 w0) hbd.1

end

#guard_axioms first

end ProverAsm.Bus.X64.Products.Halve
