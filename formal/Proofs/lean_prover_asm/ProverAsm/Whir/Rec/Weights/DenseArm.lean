module

public import ProverAsm.Whir.Rec.Weights.DenseOuts
public import ProverAsm.Whir.Rec.Weights.DenseRoom
public import ProverAsm.Whir.Rec.Weights.Arm
public import ProverAsm.Whir.Rec.Weights.Tail
public import ProverAsm.Whir.Rec.Weights.FoldState
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Whir.Rec.Rounds.FoldLast
import ProverAsm.Heavy

/-!
# The dense arm of the queries' table (x86-64)

- `dense_frees`: from directive 6229 to directive 6264 the code frees its seven buffers.
- `dense_arm`: from directive 4697 to directive 6264 the code makes the table of the queries (`AtInduced`), or ends at a refused allocation.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec)
open ProverX64V3Clmul.Whir.EvalSk (SkSpec)
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The jumps over the calls of `free`, and the directives where the tests are. -/
def jtZ : List (Nat × Nat) := [(6230, 6233), (6235, 6238), (6240, 6243), (6245, 6248), (6250, 6253), (6255, 6258), (6260, 6264)]
def cutsZ : List Nat := [6229, 6233, 6238, 6243, 6248, 6253, 6258, 6264]

/-- The ranges of the frame that the dense arm writes. -/
def armL : List (Nat × Nat) :=
  [(16, 32), (48, 64), (72, 80), (96, 112), (120, 168), (200, 208), (216, 224), (248, 280), (288, 312), (336, 368), (376, 392), (440, 448), (456, 464), (520, 536), (552, 560), (600, 624), (640, 648), (656, 664), (720, 728), (744, 752), (840, 856), (952, 984), (1168, 1192), (1880, 1888), (3136, 3176)]

/-- The places of the words of `LoopWords`. -/
def loopOffs : List Nat := [72, 120, 128, 136, 144, 160, 168, 248, 256, 264, 272, 288, 296, 336, 344, 352, 360, 440, 456, 520, 528, 552, 600, 656, 720, 840]

end

public section

theorem dense_free : freeOk jtZ cutsZ (6229, 960, 968, 6233) = true ∧ freeOk jtZ cutsZ (6233, 288, 296, 6238) = true ∧ freeOk jtZ cutsZ (6238, 360, 72, 6243) = true ∧ freeOk jtZ cutsZ (6243, 136, 144, 6248) = true ∧
    freeOk jtZ cutsZ (6248, 256, 264, 6253) = true ∧ freeOk jtZ cutsZ (6253, 120, 248, 6258) = true ∧ freeOk jtZ cutsZ (6258, 336, 344, 6264) = true := by decide +kernel

/-- The loop's words stay over a stretch that writes none of them. -/
theorem LoopWords.over [Kraken.Labels] {m0 m m' : MachineData} {mu q : Nat} {qp sp ip lp hp np tp : BitVec 64} {L : List (Nat × Nat)} (h : LoopWords m0 mu q qp sp ip lp hp np tp m) (hf : FrSame m0 recFrame frN L m.dmem m'.dmem) (hL : (loopOffs.all fun o ↦ clear L o) = true) :
    LoopWords m0 mu q qp sp ip lp hp np tp m' := by
  have c : ∀ {o v : Nat}, FrWord m0 o v m → o ∈ loopOffs → o + 8 ≤ frN → FrWord m0 o v m' := fun hw ho h' ↦ hf.frWord hw (List.all_eq_true.mp hL _ ho) h'
  exact ⟨c h.w72 (by decide) (by decide), c h.w120 (by decide) (by decide), c h.w128 (by decide) (by decide), c h.w136 (by decide) (by decide), c h.w144 (by decide) (by decide), c h.w160 (by decide) (by decide), c h.w168 (by decide) (by decide), c h.w248 (by decide) (by decide), c h.w256 (by decide) (by decide), c h.w264 (by decide) (by decide), c h.w272 (by decide) (by decide), c h.w288 (by decide) (by decide), c h.w296 (by decide) (by decide), c h.w336 (by decide) (by decide), c h.w344 (by decide) (by decide), c h.w352 (by decide) (by decide), c h.w360 (by decide) (by decide), c h.w440 (by decide) (by decide), c h.w456 (by decide) (by decide), c h.w520 (by decide) (by decide), c h.w528 (by decide) (by decide), c h.w552 (by decide) (by decide), c h.w600 (by decide) (by decide), c h.w656 (by decide) (by decide), c h.w720 (by decide) (by decide), c h.w840 (by decide) (by decide)⟩

/-- A buffer that the frame names, by its capacity and its address. -/
theorem buf_of [Kraken.Labels] {m0 m : MachineData} {c p v : Nat} {b : BitVec 64} (hc : FrWord m0 c v m) (hv : v ≠ 0) (hp : FrWord m0 p b.toNat m) : frBuf m0 c p m = [b] := by
  unfold frBuf bufAt
  rw [hc.2, ite_eq_right hv, hp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {rt : Runtime} {S Sr Sk Sm Sd N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k ks kg kb i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {st s0 : MachineState}

/-- **The seven buffers of the arm are freed**; the outputs' buffer `c` is not. -/
theorem dense_frees (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    {mu q n nb : Nat} {qp sp ip lp hp' np tp b : BitVec 64} {c : BitVec 64 × Nat} (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' (c :: (b, nb) :: (denseBlocks mu q sp ip lp hp' np tp ++ own)) st.data)
    (X : LoopWords m0 mu q qp sp ip lp hp' np tp st.data) (hmu0 : 0 < mu) (hmu : mu < 31) (hq0 : 0 < q) (hq : q ≤ 1000) (hn : n ≠ 0) (w960 : FrWord m0 960 n st.data) (w968 : FrWord m0 968 b.toNat st.data)
    (hpc : st.pc = Host.addrOf (k + 6229)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem (c :: own) recFrame σ'' lines' (c :: own) [] st'.data → st'.pc = Host.addrOf (k + 6264) → reg st'.data .r12 = reg st.data .r12 →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hnd := own_nodup hk.own hk.la
  have hl0 := (lowN_le hmu hq0 hq).1
  have hh0 := (highN_le hmu hq0 hq).1
  have h2p := Nat.two_pow_pos (mu / 2)
  have hk0 := ProverAsm.Whir.Rec.Rounds.kept_sub hk (own' := [(b, nb)] ++ ([(tp, 8 * 2 ^ (mu / 2))] ++ ([(np, 8 * mu)] ++ ([(hp', 8 * highN mu q)] ++ ([(lp, 8 * lowN mu q)] ++ ([(ip, 8 * (mu + 1))] ++ ([(sp, 8 * (mu + 1))] ++ (c :: own)))))))) (fun x hx ↦ by
    simp only [denseBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h | h | h | h | h | h <;> simp [h]) (by
    refine (List.Perm.nodup_iff ?_).mp hnd
    exact (List.perm_middle (l₁ := (b, nb) :: denseBlocks mu q sp ip lp hp' np tp) (a := c) (l₂ := own)).symm)
  have W0 := (Mid.start hk0).less (own2 := c :: own) fun x hx ↦ by
    simp only [List.mem_append]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hx))))))
  have sub : ∀ {l : List (BitVec 64 × Nat)}, ∀ x ∈ c :: own, x ∈ l ++ (c :: own) := fun x hx ↦ List.mem_append_right _ hx
  -- A free of one of them.
  have step : ∀ {x : Nat × Nat × Nat × Nat}, freeOk jtZ cutsZ x = true → x.2.1 + 8 ≤ recFrame ∧ x.2.2.1 + 8 ≤ recFrame → ∀ {σ1 : RtState} {s1 : MachineState} {p : BitVec 64 × Nat} {D : List (BitVec 64 × Nat)} {v : Nat}, FrWord m0 x.2.1 v st.data → v ≠ 0 → FrWord m0 x.2.2.1 p.1.toNat st.data →
      Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem (c :: own) recFrame σ1 lines' ([p] ++ D) [] s1.data → (∀ y ∈ c :: own, y ∈ D) → s1.pc = Host.addrOf (k + x.1) → reg s1.data .r12 = reg st.data .r12 → Reaches s0 s1 →
      (∀ st' σ'', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem (c :: own) recFrame σ'' lines' D [] st'.data → st'.pc = Host.addrOf (k + x.2.2.2) → reg st'.data .r12 = reg st.data .r12 → Reaches s0 st' → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R s1 := by
    intro x hx hco σ1 s1 p D v w1 hv w2 hM hsub hpc1 h12 hr1 cont
    have hfr : recFrame = 7816 := rfl
    have hfN : frN = recFrame + 16 := rfl
    exact free_at hp hfree H hAr hSr hx hco hM hsub (buf_of (hM.word w1 rfl (by omega)) hv (hM.word w2 rfl (by omega))).symm hpc1 hr1 fun st' σ'' h1 h2 h3 h4 ↦ cont st' σ'' h1 h2 ((h3 .r12 (by simp)).trans h12) h4
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := dense_free
  refine step f1 (by decide) w960 hn w968 W0 (fun y hy ↦ by simp only [List.mem_append]; exact .inr (.inr (.inr (.inr (.inr (.inr hy)))))) hpc rfl hr fun s1 σ1 M1 p1 e1 r1 ↦ ?_
  refine step f2 (by decide) X.w288 (by omega) X.w296 M1 (fun y hy ↦ by simp only [List.mem_append]; exact .inr (.inr (.inr (.inr (.inr hy))))) p1 e1 r1 fun s2 σ2 M2 p2 e2 r2 ↦ ?_
  refine step f3 (by decide) X.w360 (by omega) X.w72 M2 (fun y hy ↦ by simp only [List.mem_append]; exact .inr (.inr (.inr (.inr hy)))) p2 e2 r2 fun s3 σ3 M3 p3 e3 r3 ↦ ?_
  refine step f4 (by decide) X.w136 (by omega) X.w144 M3 (fun y hy ↦ by simp only [List.mem_append]; exact .inr (.inr (.inr hy))) p3 e3 r3 fun s4 σ4 M4 p4 e4 r4 ↦ ?_
  refine step f5 (by decide) X.w256 (by omega) X.w264 M4 (fun y hy ↦ by simp only [List.mem_append]; exact .inr (.inr hy)) p4 e4 r4 fun s5 σ5 M5 p5 e5 r5 ↦ ?_
  refine step f6 (by decide) X.w120 (by omega) X.w248 M5 (fun y hy ↦ List.mem_append_right _ hy) p5 e5 r5 fun s6 σ6 M6 p6 e6 r6 ↦ ?_
  exact step f7 (by decide) X.w336 (by omega) X.w344 M6 (fun y hy ↦ hy) p6 e6 r6 cont

set_option maxHeartbeats 1600000 in
/-- **The dense arm**: from `AtFolded` at directive 4697 to `AtInduced` at directive 6264. Conditions not shown together: no state is given here that meets all the premises. -/
theorem dense_arm (hp : Placed recCode k) (hsk : SkSpec ks rt Sk) (halloc : RustAllocSpec rt Sr) (hmem : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hms : MemsetSpec rt Sm) (hinv : InvTablesSpec N) (hN : ProverX64V3Clmul.Field.Inv.invStack ≤ N)
    (hpg : Placed ProverX64V3Clmul.Whir.Closure0Closure0Closure02.code kg) (hpb : Placed ProverX64V3Clmul.Whir.Closure1Closure0Closure02.code kb) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ Sd + drainFrame) (hSd : 120 ≤ Sd)
    (hSk : Sk + (recFrame + 8) ≤ S) (hSr : Sr + (recFrame + 8) ≤ S) (hSm : Sm + (recFrame + 8) ≤ S) (hNS : N + (recFrame + 8) ≤ S) (hSS : Sd + drainFrame + 8 + recFrame ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (Z : LevelSizes s level next qs) (hi0 : i ≠ 0 → 0 < before.mu - level.fold + level.logInvRate)
    (h : AtFolded rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam st.data) (hsi : reg st.data .rsi = BitVec.ofNat 64 s.mu) (hpc : st.pc = Host.addrOf (k + 4697)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 6264) ∧ (∃ σ2 own2, AtInduced rt S σ T pool wp tb cell sc a m0 σ2 own2 i level next before s z qs lam st'.data) ∧ Reaches s0 st') ∨ StageStop (recStage k) s0 st') st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hrf : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  obtain ⟨lines', hk⟩ := h.base.kept
  obtain ⟨hmu0, hmu⟩ := Z.mu
  obtain ⟨hq0, hq⟩ := Z.queries
  have hnx := Z.next
  have hN1 : 0 < s.mu - next.fold + next.logInvRate := by omega
  have hT0 : 0 < T := by
    obtain ⟨⟨_, _, -, -, -, -, t⟩, -⟩ := topo_readOk H hAr hk
    exact t
  have hmu64 : s.mu < 64 := by omega
  -- The queries and their weights.
  obtain ⟨⟨qp, ⟨⟨cq, q0, q8, q16, hcq, -⟩, hqn, hqu⟩, hqh⟩, -, ⟨pp, ⟨⟨cp, p0, p8, p16, hcp, -⟩, hpe⟩, hph⟩, -⟩ := h.queried
  have hlen : (powers lam qs.length).length = qs.length := ProverAsm.Model.Whir.Recursive.size_powersFrom _ _ _
  rw [hlen] at hph
  obtain ⟨qb, hqb, rfl, hqb2⟩ := hqh.resolve_left (by omega)
  obtain ⟨pb, hpb', rfl, hpb2⟩ := hph.resolve_left (by omega)
  have w200 : FrWord m0 200 qb.1.toNat st.data := by
    have h1 := h.queriesPtr
    have h2 : WordAt st.data.dmem (fr m0 1864) 8 qb.1.toNat := by rw [show fr m0 1864 = fr m0 1856 + 8#64 from fr_off 1856 8]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt q8
    rwa [h2.2] at h1
  have w40 : FrWord m0 40 pb.1.toNat st.data := by
    have h1 := h.powersPtr
    have h2 : WordAt st.data.dmem (fr m0 2160) 8 pb.1.toNat := by rw [show fr m0 2160 = fr m0 2152 + 8#64 from fr_off 2152 8]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt p8
    rwa [h2.2] at h1
  have hQ : Has qs.length (fun j ↦ qs.getD j 0) qb.1 st.data := fun j hj ↦ by
    show _ = qs.getD j 0
    rw [List.getD_eq_getElem _ _ hj]
    exact (ProverAsm.Bus.X64.wordAt_of_usizeAt (hqu j hj)).2
  -- The setup.
  refine dense_setup hp hsk halloc hms hinv hN hSk hSr hSm hNS hE hI htb hk (qp := qb.1) hmu0 hmu hq0 hq h.sizes.log h.count w200 (reg_nat h.powersLen) h.min h.rdi hsi hpc hr (fun st' hs ↦ .inr hs)
    fun s1 σ1 sp ip lp hp' np tp M1 p1 a12 a15 X1 b152 _ _ _ _ hsks hinvs hlz r1 ↦ ?_
  -- The loop over the queries.
  have M1s := (Mid.start M1.kept).less (own2 := (ip, 8 * (s.mu + 1)) :: (sp, 8 * (s.mu + 1)) :: own) fun x hx ↦ by
    simp only [denseBlocks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h <;> simp [h]
  refine queries_loop hp hE hI htb hS8 (own0 := own) (nq := qb.2) hmu0 hmu hq0 hq hqb hqb2 (m1 := s1.data) X1 (Q := fun j ↦ qs.getD j 0) (hQ.same fun y hy ↦ M1.same _ hqb _ (inRange_lt' (by omega))) hsks hinvs
    (fun s2 M2 p2 hL2 hH2 b152 r2 ↦ ?_) qs.length 0 (Nat.zero_add _) hq0 (M1s.norm (by decide)) p1 r1 (a12.trans (off0 _).symm) a15 (by rw [Nat.zero_mul]; exact b152)
    (fun x hx ↦ (hlz x hx).trans (by rw [lowF, ite_eq_right (Nat.not_lt_zero _)])) (fun x hx ↦ absurd hx (by rw [Nat.zero_mul]; exact Nat.not_lt_zero x))
  have X2 := X1.frame M2.frame
  have M2 := M2.less (own2 := own) fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have M12 := M1.trans_keep M2
  have bl : ∀ {x : BitVec 64 × Nat}, x ∈ denseBlocks s.mu qs.length sp ip lp hp' np tp → x ∈ denseBlocks s.mu qs.length sp ip lp hp' np tp ++ own := fun h ↦ List.mem_append_left _ h
  have hlb : (lp, 8 * lowN s.mu qs.length) ∈ denseBlocks s.mu qs.length sp ip lp hp' np tp ++ own := bl (by simp [denseBlocks])
  have hhb : (hp', 8 * highN s.mu qs.length) ∈ denseBlocks s.mu qs.length sp ip lp hp' np tp ++ own := bl (by simp [denseBlocks])
  have ll := M2.kept.la.2.2 _ (M2.kept.own.live _ hlb)
  have lh := M2.kept.la.2.2 _ (M2.kept.own.live _ hhb)
  have hLK : KsAt s2.data.dmem lp (lowA s.mu qs).toList := ks_of_has ll.1 ll.2.2.2.2.2 hL2 (low_size hmu64) fun x hx ↦ low_word hmu64 hq0 hx
  have hHK : KsAt s2.data.dmem hp' (highA s.mu qs).toList := ks_of_has lh.1 lh.2.2.2.2.2 hH2 (high_size hmu64) fun x hx ↦ high_word' hmu64 hx
  have hW2 : EsAt s2.data.dmem pb.1 (powers lam qs.length) := (Eqs.ofOwn M12.same (.inr ⟨_, hpb', rfl, by rw [hlen]; exact hpb2⟩)).es hpe
  have g1 : ∀ {o x : Nat}, clear (setupL ++ queryL) o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x s2.data := fun h h' hw ↦ M12.word hw h h'
  have w8 : FrWord m0 8 (ProverAsm.Whir.Open.itAt tb).toNat st.data := h.base.inTask
  -- The packed weights.
  refine packs_made hp hpg hmem hSr hd hbud hSd hSS hE hI htb hT0 M12.kept (mu := s.mu) (qs := qs) (ws := powers lam qs.length) hlen hmu hq0 hq (List.mem_append_right _ hpb') hpb2 hhb hW2 hHK (g1 (by decide) (by decide) w8) (g1 (by decide) (by decide) w40)
    X2.w136 X2.w144 b152 X2.w168 X2.w440 X2.w456 X2.w552 X2.w600 p2 r2 (fun st' hs ↦ .inr hs) fun s3 σ3 l3 b M3 p3 c12 cbp c952 hP3 r3 ↦ ?_
  have X3 := X2.over M3.frame (by decide)
  have g2 : ∀ {o x : Nat}, clear packL o = true → o + 8 ≤ frN → FrWord m0 o x s2.data → FrWord m0 o x s3.data := fun h h' hw ↦ M3.word hw h h'
  have hLK3 : KsAt s3.data.dmem lp (lowA s.mu qs).toList := ProverX64V3Clmul.Whir.ChunkWalk.ks_agree (fun q hq ↦ M3.same _ hlb q (by rwa [Array.length_toList, low_size hmu64] at hq)) hLK
  have hn0 : (packA s.mu qs (powers lam qs.length)).size ≠ 0 := by
    rw [pack_size]
    exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
  -- The outputs.
  refine outs_made hp hpb halloc hSr hd hbud (by omega) hSS hE hI htb hT0 M3.kept (mu := s.mu) (qs := qs) (ws := powers lam qs.length) hlen hmu hq0 hq (List.mem_cons_of_mem _ hlb) List.mem_cons_self hLK3 hP3
    (g2 (by decide) (by decide) (g1 (by decide) (by decide) w8)) X3.w256 X3.w264 X3.w272 X3.w456 X3.w552 X3.w600 c952 cbp c12 p3 r3 (fun st' hs ↦ .inr hs) fun s4 σ4 l4 c M4 p4 d12 d848 d960 d968 hT4 r4 ↦ ?_
  have X4 := X3.over M4.frame (by decide)
  refine dense_frees hp hfree hSr hE hI htb M4.kept X4 hmu0 hmu hq0 hq hn0 d960 d968 p4 r4 fun s5 σ5 M5 p5 e12 r5 ↦ ?_
  -- The cut.
  have M15 := (((M12.trans_keep (M3.less fun x hx ↦ List.mem_append_right _ hx)).trans_keep (M4.less fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx))).trans_keep (M5.less fun x hx ↦ List.mem_cons_of_mem _ hx)).norm (L' := armL) (by decide)
  have hc5 : reg s5.data .r12 = c := e12.trans d12
  have hB := weight_keep (new := [(c, 24 * 2 ^ s.mu)]) h.toWeightBase hN1 M15 (by decide)
  have u5 : ∀ {o x : Nat}, clear armL o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x s5.data := fun h h' hw ↦ M15.word hw h h'
  have hsz : (inducedTable s qs lam).toList.length = 2 ^ s.mu := by rw [Array.length_toList, inducedTable, ProverAsm.Model.Whir.Induce.size_queryTableA]
  refine .done _ (.inl ⟨p5, ⟨σ5, (c, 24 * 2 ^ s.mu) :: own, ?_⟩, r5⟩)
  refine { toWeightBase := by rw [hc5]; exact hB, later := fun hi ↦ ?_, left := ⟨u5 (by decide) (by decide) h.sizes.size, M5.word X4.w160 rfl (by decide), u5 (by decide) (by decide) h.sizes.next⟩, table := ?_, held := ?_, size := M5.word d848 rfl (by decide) }
  · have hh := (h.opened hi).held
    unfold OpenedHeld at hh
    rw [ite_eq_right hi] at hh
    obtain ⟨bb, hh⟩ := hh
    exact ⟨bb, commitment_keep M15.frame M15.same M15.sub hh (hi0 hi) (by decide) (by decide) fun _ hb _ ↦ hb⟩
  · rw [hc5]
    exact (Eqs.ofOwn M5.same (.inr ⟨_, List.mem_cons_self, rfl, by rw [hsz]⟩)).es hT4
  · rw [hc5]
    exact .inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩

end

#guard_axioms dense_frees
#guard_axioms dense_arm

end

end ProverAsm.Whir.Rec.Weights
