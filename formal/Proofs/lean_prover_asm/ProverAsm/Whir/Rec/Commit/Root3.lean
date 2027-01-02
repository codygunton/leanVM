module

public import ProverAsm.Whir.Rec.Commit.Root2
public import ProverAsm.Whir.Rec.Commit.Grown
import all ProverAsm.Whir.Rec.Commit.Walks3
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level's next commitment: the root

- `own_readOk`: a part of a held block as a region that a walk reads.
- `psRc_pre`: a call on the `ProverState` that reads the round constants and a range of the frame.
- `root_add` (2818 to 2829): `add_root` of the tree's last node.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (ProofGrown VecHdr PsHeap rcSize PsCallPre addRootSym addRootStack AddRootPre AddRootPost rootObserved)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverAsm.Statement.Whir (PsBufs proverStateBytes)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts at directive 2818: `q` is the address of the last node. -/
def gJ3 (a : RecArgs) (m0 m : MachineData) (nodes q : BitVec 64) (len : Nat) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 24 => a.ps
  | 30 => q
  | 31 => nodes
  | 32 => BitVec.ofNat 64 len
  | 40 => BitVec.ofNat 64 (wordOf m.dmem q 8)
  | 41 => BitVec.ofNat 64 (wordOf m.dmem (off q 8) 8)
  | 42 => BitVec.ofNat 64 (wordOf m.dmem (off q 16) 8)
  | 43 => BitVec.ofNat 64 (wordOf m.dmem (off q 24) 8)
  | _ => 0

def limJ3 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 3144, 3176)]

end

public section

theorem addRoot_callee : addRootSym ∈ recCallees := callee_mem 2828 (by decide +kernel) (by decide +kernel)

theorem digest_length (x : Digest256) : (KeccakHash.digestBytes x).length = 32 := by
  unfold KeccakHash.digestBytes
  rw [length_flatMap (n := 8) (fun w ↦ by simp [KeccakHash.wordBytes]), Vector.length_toList]

/-- The last digest of a list in memory. -/
theorem digest_last {d : DataMem} {p : BitVec 64} {hs : List Digest256} (h : DigestsAt d p hs) (h0 : hs ≠ []) : BytesAt d (off p (32 * (hs.length - 1))) (KeccakHash.digestBytes (hs.getLast h0)) := fun i hi ↦ by
  have e : hs.flatMap KeccakHash.digestBytes = hs.dropLast.flatMap KeccakHash.digestBytes ++ KeccakHash.digestBytes (hs.getLast h0) := by
    conv_lhs => rw [← List.dropLast_append_getLast h0, List.flatMap_append]
    simp
  have e1 : (hs.dropLast.flatMap KeccakHash.digestBytes).length = 32 * (hs.length - 1) := by rw [length_flatMap digest_length, List.length_dropLast]
  have h1 := h.2
  rw [e] at h1
  have h2 := h1 (32 * (hs.length - 1) + i) (by rw [List.length_append, e1]; omega)
  rw [show off p (32 * (hs.length - 1)) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (32 * (hs.length - 1) + i) by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h2]
  rw [List.getElem_append_right (by omega)]
  simp only [e1, Nat.add_sub_cancel_left]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {pb : PsBufs} {f : Nat}

theorem own_readOk (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m)
    {p : BitVec 64} {c o n : Nat} (hb : (p, c) ∈ own) (h0 : 0 < n) (hn : o + n ≤ c) : ReadOk S 8 m0 m.dmem (off p o, n) := by
  obtain ⟨hm, hw, -⟩ := hk.la.2.2 _ (hk.own.live _ hb)
  have hw : p.toNat + c ≤ 2 ^ 64 := hw
  have hin : ∀ q, InRange (off p o) n q → InRange p c q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  refine ⟨h0, ?_, fun i hi ↦ mapped_in hm (hin _ (inRange_lt' hi)), fun q hq ↦ ⟨hk.own_stk H hb (hin q hq), fun hx ↦ ?_⟩⟩
  · have e : (off p o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
    show (off p o).toNat + n ≤ 2 ^ 64
    omega
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    have e : off (rspOf m0) 8 + BitVec.ofNat 64 i = slot m0 recFrame (recFrame + 8 + i) := by
      unfold slot off
      rw [show recFrame + 8 + i = recFrame + (8 + i) by omega, BitVec.ofNat_add recFrame, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := slot_cases H hAr (F := recFrame) (by omega) (o := recFrame + 8 + i) (by show _ < recFrame + 8 + 8; omega)
    rw [← e] at hs
    exact (hk.own_src hb (hin _ hq)).elim hs.1.1 fun ⟨r, hr, hi⟩ ↦ hs.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hi⟩

/-- **A call on the `ProverState`** that reads the round constants and the `n` bytes of the frame from `o`. -/
theorem psRc_pre (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) (hn : Sr + (recFrame + 8) ≤ S) {o n : Nat} (h0 : 0 < n) (ho : o + n + 48 ≤ recFrame)
    (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem a.ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup) :
    PsCallPre rt Sr σ' a.ps sp proof openings (heapOf pb) [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (fr m0 o, n)] m := by
  have H := home_of hE hI htb
  have R := ro_of hE hI
  have hr := R.off _ rc_region
  have hF : 48 ≤ recFrame := by decide
  obtain ⟨s1, s2, s3, s4⟩ := slot_region H (args_of hE hI) hk hF hn ho
  have hH := heap_of H hk hps hbl hnd
  obtain ⟨c1, c2, c3⟩ := caps_lt hps
  have hB := blocks_heapOf c1 c2 c3
  refine psCallPre H hk (by omega) hn (by decide) hH (fun b hb ↦ hbl b (hB ▸ hb)) ?_ (fun r hr' ↦ ?_) fun r hr' q hq ↦ ?_
  · refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr'
    exact Fragment.apart_of_disjoint (by show 0 < rcSize; decide) h0 hr.1.1 s1 fun q h1 h2 ↦ (R.now H hk ⟨_, rc_region, h1⟩).2.2.2.2.2 (s4 q h2).2.2.2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact ⟨by show 0 < rcSize; decide, hr.1.1⟩
    · exact ⟨h0, s1⟩
  · have sub : ∀ q, InRegions (heapOf pb).blocks q → InRegions own q := fun q ⟨b, hb, h⟩ ↦ ⟨b, hbl b (hB ▸ hb), h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := ro_region H R hk (by omega) hn ⟨_, rc_region, hq⟩
      exact ⟨h1, h2, h3, fun h ↦ h4 (sub q h)⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := s4 q hq
      exact ⟨h1, h2, h3, fun h ↦ h4 (sub q h)⟩

/-- **From 2818 to 2829: `add_root`.** -/
theorem root_add (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k)
    (hspec : ∀ σ sp proof openings h root, SpecOrAbort (Kraken.label! addRootSym) (AddRootPre rt Sr σ sp proof openings h root) (AddRootPost rt Sr σ sp proof openings h root)) (hSr : addRootStack Sr + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 2818)) (hr : Reaches s0 st) (r15 : reg st.data .r15 = fr m0 3136)
    {nodes : BitVec 64} {cap : Nat} {hs : List Digest256} (hv : VecAt st.data.dmem (fr m0 2808) nodes hs.length) (hd : DigestsAt st.data.dmem nodes hs) (h0 : hs ≠ []) (hb : (nodes, cap) ∈ own) (hc : 32 * hs.length ≤ cap)
    (w7824 : FrWord m0 7824 a.ps.toNat st.data)
    (hps : ProverAsm.Statement.Whir.ProverStateAt st.data.dmem a.ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup) (hg : sp.ground = none)
    {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (v : VecHdr), CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines' (without own ((hdrOf pb.proof).block 1) ++ v.block 1) st'.data →
      FrSame m0 recFrame frN (frOf limJ3) st.data.dmem st'.data.dmem → OwnSame (without own ((hdrOf pb.proof).block 1)) st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + 2829) → reg st'.data .r15 = fr m0 3136 →
      (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length →
      ProverAsm.Statement.Whir.ProverStateAt st'.data.dmem a.ps (rootObserved sp (hs.getLast h0)) (proof ++ KeccakHash.digestBytes (hs.getLast h0)) openings (withProof pb v) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have hl0 : 0 < hs.length := List.length_pos_iff.mpr h0
  have hlw : hs.length < 2 ^ 60 := by
    have h1 : nodes.toNat + cap ≤ 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ hb)).2.1
    omega
  obtain ⟨q, hq⟩ : ∃ q, q = off nodes (32 * (hs.length - 1)) := ⟨_, rfl⟩
  have hro := own_readOk H hAr hS hk (o := 32 * (hs.length - 1)) (n := 32) hb (by decide) (by omega)
  rw [← hq] at hro
  have hA : Reads atJ3 recFrame 8 S m0 st.data.dmem (gJ3 a m0 st.data nodes q hs.length) [(q, 32)] :=
    ⟨rfl, fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hro, List.pairwise_singleton _ _, by decide⟩
  obtain ⟨cp, -, u8, u16, -⟩ := hv
  have w2816 : FrWord m0 2816 nodes.toNat st.data := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt u8
    rwa [← fr_off] at this
  have w2824 : FrWord m0 2824 hs.length st.data := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt u16
    rwa [← fr_off] at this
  have hqw : ∀ j, j + 8 ≤ 32 → WordAt st.data.dmem (off q j) 8 (BitVec.ofNat 64 (wordOf st.data.dmem (off q j) 8)).toNat := fun j hj ↦ word_self fun i hi ↦ by
    have := hro.map (j + i) (by simp only; omega)
    show (st.data.dmem.get? (off q j + BitVec.ofNat 64 i)).isSome
    rwa [show off q j + BitVec.ofNat 64 i = q + BitVec.ofNat 64 (j + i) by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  have e0 : off q 0 = q := by unfold off; simp
  refine ro_walk H hAr hA hk hS hp wJ3 hpc ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ hr ?_
  · intro p hp'
    simp only [atJ3, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact r15.trans (hA.eval_ptr (k := k) 3136).symm
  · intro w hw hw0
    simp only [atJ3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, by decide, w2816⟩
    · exact ⟨rfl, by decide, word_nat w2824⟩
    · exact ⟨rfl, by decide, w7824⟩
    all_goals exact absurd hw0 (by decide)
  · intro w hw hw0
    have hb1 : (atJ3.envAt k (gJ3 a m0 st.data nodes q hs.length) st.data).base 1 = q := rfl
    have key : ∀ j, j + 8 ≤ 32 → ∀ i < 8, st.data.dmem.get? (q + BitVec.ofNat 64 (j + i)) = some (Sym.byteOf (BitVec.ofNat 64 (wordOf st.data.dmem (off q j) 8)) i) := fun j hj i hi ↦ by
      have := known_word (d := st.data) (hqw j hj) hi
      rwa [show off q j + BitVec.ofNat 64 i = q + BitVec.ofNat 64 (j + i) by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
    simp only [atJ3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · exact absurd rfl hw0
    · exact absurd rfl hw0
    · intro i hi
      have := key 0 (by decide) i hi
      rw [e0] at this
      exact this
    · exact key 8 (by decide)
    · exact key 16 (by decide)
    · exact key 24 (by decide)
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  · intro p hp'
    obtain rfl := List.mem_singleton.mp hp'
    show BinOp.apply .add .W64 nodes (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 hs.length) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 5)) = q + BitVec.ofInt 64 0
    rw [ProverAsm.Commit.X64.Keep.sub_nat hl0 (by omega), shl_nat _ (by decide), hq, Nat.mul_comm _ (2 ^ 5)]
    simp only [BinOp.apply, low_W64, ext_W64, off]
    simp
  · exact ⟨trivial, rfl, trivial⟩
  refine ⟨fun _ h _ ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .ult .W64 (BitVec.ofNat 64 hs.length) (BitVec.ofNat 64 1) = true := h.2.1.1
    rw [ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide)] at h
    have := of_decide_eq_true h
    omega
  have hpc1 : st1.pc = Kraken.label! addRootSym ∧ retOf st1.data = Host.addrOf (k + 2829) := hl.2.2
  have hM1 := (Mid.start hk).leaf H hAr hS hA hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limJ3) (by decide +kernel) (by decide)
  have hk1 := hM1.kept
  have g1 : reg st1.data .rdi = a.ps := hl.1.regs .rdi _ rfl
  have g2 : reg st1.data .rsi = fr m0 3136 := (hl.1.regs .rsi (.ptr 0 3144) rfl).trans (hA.eval_ptr (k := k) 3136)
  have g3 : reg st1.data .r15 = fr m0 3136 := (hl.1.regs .r15 (.ptr 0 3144) rfl).trans (hA.eval_ptr (k := k) 3136)
  have mv : ∀ j < 4, Moves st.data.dmem st1.data.dmem (off q (8 * j)) (fr m0 (3136 + 8 * j)) 8 := fun j hj ↦ by
    have h : ∀ j < 4, hasWord atJ3 wJ3.S1 0 (3136 + 8 * j + 8) (.var (40 + j)) = true := by decide +kernel
    have h1 := ro_fr hA hl (h j hj)
    have h2 : ∀ j < 4, ((Sym.var (40 + j)).eval (atJ3.envAt k (gJ3 a m0 st.data nodes q hs.length) st.data)) = BitVec.ofNat 64 (wordOf st.data.dmem (off q (8 * j)) 8) := fun j hj ↦ by
      rcases j with _ | _ | _ | _ | j
      · rw [Nat.mul_zero, e0]; rfl
      · rfl
      · rfl
      · rfl
      · omega
    rw [h2 j hj] at h1
    exact moves_word (hqw (8 * j) (by omega)) h1
  have hroot : BytesAt st1.data.dmem (fr m0 3136) (KeccakHash.digestBytes (hs.getLast h0)) := fun i hi ↦ by
    have hi' : i < 32 := by
          rwa [digest_length] at hi
    have h1 := mv (i / 8) (by omega) (i % 8) (by omega)
    rw [fr_off] at h1
    unfold off at h1
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h1
    have h2 := digest_last hd h0 i hi
    rw [← hq] at h2
    exact h1.trans h2
  have hps1 : ProverAsm.Statement.Whir.ProverStateAt st1.data.dmem a.ps sp proof openings pb := by
    refine Eqs.proverState (fun i hi ↦ ?_) hM1.same hbl hps
    exact (ro_leaf H hAr hA hk (by decide) hS hl rfl (by omega) (f' := recFrame + 8) (o := 0) (lim := limJ3) (by decide +kernel) (by decide)).2.2 _ fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, inRange_lt' hi⟩
  have hpre : AddRootPre rt Sr σ' sp proof openings (heapOf pb) (hs.getLast h0) st1.data := by
    unfold AddRootPre
    dsimp only
    rw [g1, g2]
    exact ⟨psRc_pre hE hI htb hk1 hSr (by decide) (by decide) hps1 hbl hnd, rcAt hE hI htb hk1, hg, hroot⟩
  refine call_step (hspec σ' sp proof openings (heapOf pb) _) hpc1.1 hpre hr1 (fun st2 hpc2 hsp2 hq hr2 ↦ ?_) fun st2 hr2 ha ↦ stop st2 (rec_sub addRoot_callee hr1 hpc1.1 hr2 ha)
  unfold AddRootPost at hq
  rw [g1] at hq
  obtain ⟨σ'', v, k1, k2, k3, k4, k5, k6⟩ := grown_back H hAr hk1 hSr hps1 hbl hq (fun h ↦ by have := congrArg List.length h; rw [List.length_append, digest_length] at this; simp at this) (rsp_back H hk1 hS hsp2)
  refine cont st2 σ'' v k1 (by simpa only [List.append_nil, List.nil_append] using hM1.frame.trans k2) ((hM1.same.sub fun b hb ↦ (mem_without.mp hb).1).trans k3) (hpc2.trans hpc1.2) ((k4 _ rfl).trans g3) k5 k6 hr2

end

end

end ProverAsm.Whir.Rec.Commit
