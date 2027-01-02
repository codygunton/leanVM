module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Runtime.X64.ReserveFs
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Bus.X64.Products.One.Proof
import all ProverAsm.Bus.X64.Products.One.Proof
import ProverAsm.Bus.X64.Products.One.Nodes
import all ProverAsm.Bus.X64.Products.One.Nodes
import ProverAsm.Bus.X64.Products.One.Walks
import all ProverAsm.Bus.X64.Products.One.Walks
import ProverAsm.Bus.X64.Products.One.Model
import ProverAsm.Bus.X64.Products.Push.Cuts
import ProverAsm.Bus.X64.Products.Round.Bytes
import all ProverAsm.Bus.X64.Products.Round.Bytes
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Begin.Entry
import all ProverAsm.Bus.X64.Products.Begin.Entry
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Model.Gkr.Products.Build
import ProverAsm.Model.Gkr.Products.Levels
import ProverAsm.Transcript.X64Tier.Common
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# A step of one level, whole

`sends`: the nodes are sent in order. `one_part`: the part `Parts.one`, from the head of the step to the head of the next or to the walk's end. Its one other end is a refused allocation: of the proof's growth or of the next
point's buffer.
-/

namespace ProverAsm.Bus.X64.Products.One

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.Roots ProverAsm.Bus.X64.Products.Push
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexStack rcSize RcAt VecHdr)
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Products.Children (observedAll)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The parity test, the level below and the test of the first tree's number of levels. -/
theorem parity : ∀ n < 60, n % 2 = 1 → CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false ∧
    (BinOp.add.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615)).toNat = n - 1 ∧
    CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 (n + 1)) = true := by decide +kernel

/-- One node's end is the next one's start. -/
theorem node_chain : ∀ e < 5, (node e).next = (node (e + 1)).cnt ∧ (node e).out = (node (e + 1)).src := by decide

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l2 : List (BitVec 64 × Nat)} {B : Bufs} {nd : Nat → E} {x : BitVec 64}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps stepL (treesOf B g) h0 lines

/-- **The nodes from `e` on are sent, in order**, to 1794. -/
theorem sends (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k) (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S)
    (Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem) (hres : ReserveFull AllocAbort rt Sr) (hSr : Sr + 3184 ≤ S)
    (h13 : reg h0 .r13 = BitVec.ofNat 64 (2 ^ 59)) (h592 : FW m0 h0 592 (off (reg m0 .rdx) 240).toNat) (h64 : FW m0 h0 64 (reg m0 .rdx).toNat) (stop : ∀ st', ProductsRefused k s0 st' → R st') :
    ∀ (n e : Nat) {σ' : RtState} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {st : MachineState}, e + (n + 1) = 6 → Path' (depth m0) (treesOf B g) l2 σ' pv sp bytes st.data → NodesAt m0 nd allWs st.data.dmem → Between6 nd x st.data →
      reg st.data (node e).src = reg m0 .rdx → (g.ps.proof ++ bytes).length + 24 * n < 2 ^ 61 → st.pc = Host.addrOf (k + (node e).cnt) → Reaches s0 st →
      (∀ st' σ'' pv', st'.pc = Host.addrOf (k + 1794) → Path' (depth m0) (treesOf B g) l2 σ'' pv' (observedAll sp ((List.range' e (n + 1)).map nd)) (bytes ++ ((List.range' e (n + 1)).map nd).flatMap E.toBytes) st'.data →
        NodesAt m0 nd allWs st'.data.dmem → Between6 nd x st'.data → FrSame m0 [(672, 696)] st.data.dmem st'.data.dmem → reg st'.data .rcx = reg m0 .rdx → Reaches s0 st' → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st
  | n, e, σ', pv, sp, bytes, st, he, P, W, G, hsrc, hlen, hpc, hs, cont => by
    refine send_node H hp hD hDS Rc hrc hres hSr (e := e) (by omega) P h13 h592 h64 W G hsrc (by omega) hpc hs stop fun st1 σ1 pv1 hpc1 P1 W1 G1 f1 o1 hs1 ↦ ?_
    cases n with
    | zero =>
      obtain rfl : e = 5 := by omega
      exact cont st1 σ1 pv1 hpc1 (by rw [show ((List.range' 5 (0 + 1)).map nd).flatMap E.toBytes = (nd 5).toBytes from List.append_nil _]; exact P1) W1 G1 f1 o1 hs1
    | succ n =>
      obtain ⟨c1, c2⟩ := node_chain e (by omega)
      have hl : (nd e).toBytes.length = 24 := NativeProver.Transcript.length_toBytes _
      refine sends H hp hD hDS Rc hrc hres hSr h13 h592 h64 stop n (e + 1) (by omega) P1 W1 G1 (by rw [← c2]; exact o1) (by simp only [List.length_append, hl] at hlen ⊢; omega) (by rw [← c1]; exact hpc1) hs1
        fun st2 σ2 pv2 hpc2 P2 W2 G2 f2 o2 hs2 ↦ cont st2 σ2 pv2 hpc2 ?_ W2 G2 (f1.into f2 rfl) o2 hs2
      rw [List.append_assoc] at P2
      exact P2

end

/-- **A step of one level of `prove_products_with`**: from its head to the head of the next step, or to the walk's end where no level is left. It is the part `Parts.one`. -/
public theorem one_part [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat}
    (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hp : Placed productsCode k) (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S) (hres : ReserveFull AllocAbort rt Sr) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hSr : Sr + 3184 ≤ S) (j : Nat) (hj : leftAt g.D j % 2 = 1) :
    Part k 1457 (Step rt S σ T pool wp tb cell sc g m0 j)
      fun st ↦ if leftAt g.D j = 1 then At k 1358 (Done rt S σ T pool wp tb cell sc g m0) st else At k 1457 (Step rt S σ T pool wp tb cell sc g m0 (j + 1)) st := by
  obtain rfl := odd_first hj
  have hodd : g.D % 2 = 1 := hj
  rintro m ⟨s, sp, bytes, σ1, lines, B, P, h⟩
  have w := h.walking
  have H := home_of hC (by omega)
  have hD60 := Begin.depth_lt H hC
  have hps := hC.pre.2.2.2.2.2.2.2.2.1
  have hrc : RcAt m0.dmem := hps.2.2
  have hT := hC.pre.2.2.2.2.2.2.2.2.2.1.1
  have hsz := fun t ↦ (hC.pre.2.2.2.2.2.1 t).2.1
  have hlv := ProverAsm.Transcript.X64Tier.ProverStateAt.live hps.1
  have hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live := fun b hb ↦ hlv b (by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb)
  have Rr := ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩
  have Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] := Rr.sub fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have hrod : (".LCPI384_6", reduceNibbles) ∈ productsRodata := by decide +kernel
  have hone : (oneL, wordsLE [1, 0, 0]) ∈ productsRodata := by decide +kernel
  have Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(".LCPI384_6", reduceNibbles)]) := Rr.sub fun r hr ↦ List.mem_append_right _ (by
    rw [List.mem_singleton.mp hr]; exact List.mem_map.mpr ⟨_, hrod, rfl⟩)
  have Ro : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(oneL, wordsLE [1, 0, 0])]) := Rr.sub fun r hr ↦ List.mem_append_right _ (by
    rw [List.mem_singleton.mp hr]; exact List.mem_map.mpr ⟨_, hone, rfl⟩)
  have hT6 : TablesAt m0 S [(".LCPI384_6", reduceNibbles)] := fun t ht ↦ by rw [List.mem_singleton.mp ht]; exact hT _ hrod
  have hT1 : TablesAt m0 S [(oneL, wordsLE [1, 0, 0])] := fun t ht ↦ by rw [List.mem_singleton.mp ht]; exact hT _ hone
  have hga : GotApart (Kraken.label! ".LCPI384_6").toBitVec 16 := hC.constants.2.2 _ (List.mem_map.mpr ⟨_, hrod, rfl⟩)
  have hpf := hC.proof
  have hlt := (Round.steps_sent hsz (by omega) 0 h.state).2
  have h12 : reg m .r12 = BitVec.ofNat 64 (24 * g.D - 8) := h.r12
  have h14 : reg m .r14 = BitVec.ofNat 64 g.D := h.r14
  have hpt : s.point = [] := List.length_eq_zero_iff.mp (h.pointLen.1.trans (Nat.sub_self _))
  have hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ1 lines (treesOf B g ++ B.proof.block 1 ++ P.block 24) m := (kept_body H).mp w.kept
  have P0 : Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps stepL (treesOf B g) m lines (depth m0) (treesOf B g) (P.block 24) σ1 B.proof sp bytes m :=
    Path.start hk w.transcript fun _ h ↦ List.mem_append_left _ h
  have trees : ∀ {m' : MachineData} {l2 σ'' pv' sp' bytes'}, Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps stepL (treesOf B g) m lines (depth m0) (treesOf B g) l2 σ'' pv' sp' bytes' m' →
      ∀ u : Fin 3, TreeAt g m0 B (2624 + 24 * u.val) g.D u m' := fun {m' l2 σ'' pv' sp' bytes'} P' u ↦ (w.trees u).keep (m' := m') (by
        have := (P'.frame.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
        rwa [off, ← gf_add] at this) P'.own (Roots.tree_mem (B := B) (g := g) u)
  have w64 : ∀ {m' : MachineData} {l2 σ'' pv' sp' bytes'}, Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps stepL (treesOf B g) m lines (depth m0) (treesOf B g) l2 σ'' pv' sp' bytes' m' →
      FW m0 m' 64 (reg m0 .rdx).toNat := fun P' ↦ P'.frame.word rfl (by decide) w.fixed.ps
  have base1 : ∀ {d : MachineData}, (Sym.ptr 1 0).eval (atDraw.envAt k (ghosts m0 [reg m0 .rdx]) d) = reg m0 .rdx := fun {d} ↦ by
    show Env.base _ 1 + BitVec.ofInt 64 0 = _
    rw [base_at (A := atDraw) (i := 0) (r := (reg m0 .rdx, 8)) rfl rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- the combiner, which the step does not use
  refine P0.draw (st := ⟨m, Host.addrOf (k + 1457)⟩) H (psIn g m0) hD hDS Rc hrc hp (xs := []) (ws := [fw 64 (.ptr 1 0)]) (vs := []) (o := 2816) (by decide) wDraw (keep := [.rbx, .r12, .r14]) (by decide +kernel) rfl rfl
    (fun _ h ↦ by cases h) (fun w' hw' ↦ by rw [List.mem_singleton.mp hw']; exact frame_in H (A := atDraw) rfl (.of w.fixed.ps (congrArg BitVec.toNat base1))) (Reaches.refl _) fun st1 hpc1 P1 _ _ r1 hs1 ↦ ?_
  -- the parity
  obtain ⟨p1, p2, p3⟩ := parity g.D hD60 hodd
  have hrs : atPar.regions (ghosts m0 [0, 0, 0, 0, 0, BitVec.ofNat 64 g.D, 0, BitVec.ofNat 64 (g.D + 1)]) = frameReg m0 :: [] := rfl
  refine P1.run H (psIn g m0) hp wPar hrs (fun _ h ↦ by cases h) .nil hpc1 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨trivial, trivial, trivial, trivial⟩ hs1 ⟨⟨8, [], depth m0, by decide +kernel, by omega, fun st2 hl _ _ _ _ ↦ ?_⟩, ⟨8, [(128, 136)], depth m0, by decide +kernel, by omega, fun st2 hl _ _ _ _ ↦ ?_⟩,
      ⟨8, [(128, 136)], depth m0, by decide +kernel, by omega, fun st2 hl hs2 P2 _ _ ↦ ?_⟩, trivial⟩
  · simp only [atPar, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact (P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact (r1 .r14 (.tail _ (.tail _ (.head _)))).trans h14
  · rw [List.mem_singleton.mp hw']; exact frame_in H hrs (.ofNat (at_words (o := 2624) (trees P1 0).outer).2.2)
  · exact absurd (p1.symm.trans hl.2.1.1) (by decide)
  · have : (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 g.D) (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 (g.D + 1))) = true := hl.2.1.1
    rw [p3] at this
    cases this
  have a2 : FW m0 st2.data 128 (g.D - 1) := p2 ▸ tmpl_word H hrs hl (o := 128) (v := .bin .add .W64 (.var 23) (.lit 18446744073709551615)) (by decide +kernel)
  have x2 : reg st2.data .r12 = BitVec.ofNat 64 (24 * g.D - 8) := ((tmpl_reg hl (show wPar.S1.reg .r12 = some (.reg .r12) by decide +kernel)).trans (r1 .r12 (.tail _ (.head _)))).trans h12
  -- the three trees' nodes
  refine pick H hp Ro hT1 (t := 0) (i' := 1497) hodd (hsz 0) P2 (trees P2 0) x2 hD60 wPick0 (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ hl.2.2 hs2 fun st3 p q hpc3 P3 f3 ax cx D3 r3 hs3 ↦ ?_
  refine load H hp (nd := child g) (t := 0) (i' := 1511) (by decide) P3 D3 ax cx (by omega) hD60 (w64 P3) (f3.word rfl (by decide) a2) (fun _ ↦ (at_words (o := 2648) (trees P3 1).outer).2.2) (G := wLoad0.S1) wLoad0
    (fun lf hlf ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl
      exacts [.inr ⟨rfl, by decide +kernel, rfl, by decide⟩, .inl ⟨_, rfl⟩]) (lim := [(48, 56), (160, 168), (96, 104), (224, 232)]) (by decide +kernel) hpc3 hs3 fun st4 hpc4 P4 f4 W4 l4 r4 _ hs4 ↦ ?_
  have a4 := f4.word rfl (by decide) (f3.word rfl (by decide) a2)
  have x4 := ((r4 .r12 (by decide +kernel)).trans (r3 .r12 (.tail _ (.head _)))).trans x2
  have bx4 := l4 .rbx 1 0 (by decide) (by decide) (by decide +kernel)
  have by4 := l4 .r14 1 1 (by decide) (by decide) (by decide +kernel)
  refine pick H hp Ro hT1 (t := 1) (i' := 1523) hodd (hsz 1) P4 (trees P4 1) x4 hD60 wPick1 (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ hpc4 hs4 fun st5 p q hpc5 P5 f5 ax cx D5 r5 hs5 ↦ ?_
  refine load H hp (nd := child g) (t := 1) (i' := 1540) (by decide) P5 D5 ax cx (by omega) hD60 (w64 P5) (f5.word rfl (by decide) a4) (fun _ ↦ (at_words (o := 2672) (trees P5 2).outer).2.2) (G := wLoad1.S1) wLoad1
    (fun lf hlf ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl
      exacts [.inr ⟨rfl, by decide +kernel, rfl, by decide⟩, .inl ⟨_, rfl⟩]) (lim := [(40, 48), (56, 64), (336, 344), (464, 472), (576, 592), (1440, 1448)]) (by decide +kernel) hpc5 hs5 fun st6 hpc6 P6 f6 W6 l6 r6 _ hs6 ↦ ?_
  have a6 := f6.word rfl (by decide) (f5.word rfl (by decide) a4)
  have x6 := ((r6 .r12 (by decide +kernel)).trans (r5 .r12 (.tail _ (.head _)))).trans x4
  have bx6 := ((r6 .rbx (by decide +kernel)).trans (r5 .rbx (.head _))).trans bx4
  have by6 := ((r6 .r14 (by decide +kernel)).trans (r5 .r14 (.tail _ (.tail _ (.head _))))).trans by4
  have bz6 := l6 .r15 1 1 (by decide) (by decide) (by decide +kernel)
  have V6 := (W4.keep f5 (by decide)).keep f6 (by decide)
  refine pick H hp Ro hT1 (t := 2) (i' := 1552) hodd (hsz 2) P6 (trees P6 2) x6 hD60 wPick2 (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ hpc6 hs6 fun st7 p q hpc7 P7 f7 ax cx D7 r7 hs7 ↦ ?_
  refine load H hp (nd := child g) (t := 2) (i' := 1564) (by decide) P7 D7 ax cx (by omega) hD60 (w64 P7) (f7.word rfl (by decide) a6) (fun h ↦ absurd h (by decide)) (G := wLoad2.S0) wLoad2
    (fun lf hlf ↦ .inl ⟨_, List.mem_singleton.mp hlf⟩) (lim := [(304, 312), (352, 368), (384, 400), (512, 520)]) (by decide +kernel) hpc7 hs7 fun st8 hpc8 P8 f8 W8 l8 r8 d8 hs8 ↦ ?_
  have a8 := f8.word rfl (by decide) (f7.word rfl (by decide) a6)
  have G8 : Between6 (child g) (BitVec.ofNat 64 (24 * g.D - 8)) st8.data := ⟨((r8 .rbx (by decide +kernel)).trans (r7 .rbx (.head _))).trans bx6, ((r8 .r14 (by decide +kernel)).trans (r7 .r14 (.tail _ (.tail _ (.head _))))).trans by6,
    ((r8 .r15 (by decide +kernel)).trans (r7 .r15 (.tail _ (.tail _ (.tail _ (.head _)))))).trans bz6, ((r8 .r12 (by decide +kernel)).trans (r7 .r12 (.tail _ (.head _)))).trans x6⟩
  have V8 : NodesAt m0 (child g) allWs st8.data.dmem := fun w' hw' ↦ by
    rcases List.mem_append.mp hw' with hw' | hw'
    · rcases List.mem_append.mp hw' with hw' | hw'
      · exact (V6.keep f7 (by decide)).keep f8 (by decide) w' hw'
      · exact (W6.keep f7 (by decide)).keep f8 (by decide) w' hw'
    · exact W8 w' hw'
  -- they are sent
  refine sends H hp hD hDS Rc hrc hres hSr (nd := child g) (R := fun st ↦ _ ∨ ProductsRefused k _ st) w.r13 w.ends.proof w.fixed.ps (fun _ h ↦ .inr h) 5 0 rfl P8 V8 G8 (d8 (by decide +kernel)) (by rw [List.length_append]; omega) hpc8 hs8
    fun st9 σ9 pv9 hpc9 P9 V9 G9 f9 cx9 hs9 ↦ ?_
  have a9 := f9.word rfl (by decide) a8
  refine values H hp hD hDS Rc hrc Rt hT6 hga hop hmal hSr P9 V9 G9 cx9 hpc9 hs9 (fun _ h ↦ .inr h) fun st10 σ10 q c sp' hsm hpc10 hq0 hq8 P10 e10 ev10 f10 ax10 x10 hs10 ↦ ?_
  refine put H hp hop hfree hSr P10 (P10.frame.word rfl (by decide) h.pointCap.1) (P10.frame.word rfl (by decide) h.pointPtr.1) e10 ax10 x10 hpc10 hs10 fun st11 σ11 hpc11 P11 f11 e11 r15 x11 hs11 ↦ ?_
  have hst := one_run h.state hodd hpt (fun t ↦ by
    rw [layersOf, ProverAsm.Model.Gkr.getD_treeLayers _ _ _ (by omega), ProverAsm.Model.Gkr.size_treeLevel_pow (hsz t) (by omega), show g.D - (g.D - 1) = 1 by omega, Nat.pow_one]) (fun _ ↦ rfl) (Prod.mk.eta (p := sampled sp)).symm hsm
  exact (next H hp hD60 hodd w.toBetween w.r13 (by have := h.rounds; rwa [show g.D + leftAt g.D 0 % 2 - leftAt g.D 0 = 1 by show g.D + g.D % 2 - g.D = 1; omega] at this) hst rfl (Ag.es ev10 (f11.ag (n := 24 * 3) rfl (by decide))) P11 hq0 hq8
    e11 r15 x11 (f11.word rfl (by decide) (f10.word rfl (by decide) a9)) hpc11 hs11).mono fun _ ↦ .inl

#guard_axioms one_part

end ProverAsm.Bus.X64.Products.One
