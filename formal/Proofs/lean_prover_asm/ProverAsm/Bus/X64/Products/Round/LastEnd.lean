module

public import ProverAsm.Bus.X64.Products.Round.LastSteps
import ProverAsm.Bus.X64.Products.Round.LastWalks
public import ProverAsm.Bus.X64.Products.Halve.Cuts
import ProverAsm.Bus.X64.Products.Halve.Walks
import ProverAsm.Bus.X64.Products.Halve.Run
import all ProverAsm.Bus.X64.Products.Halve.Run
import ProverAsm.Bus.X64.Products.Kit.Kept
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Bus.X64.Products.Two.Take
import all ProverAsm.Bus.X64.Products.Two.Take
import ProverAsm.Bus.X64.Products.Two.Room
import all ProverAsm.Bus.X64.Products.Two.Room
import ProverAsm.Bus.X64.Products.Two.Runs
import all ProverAsm.Bus.X64.Products.Two.Runs
import ProverAsm.Bus.X64.Products.Two.ScalFacts
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Bus.X64.LayoutTables.Clone.Tree
import ProverAsm.Heavy

/-!
# The last round's fold of a tree, its end (6056 to 5485 or 2689)

`store_tree`: the old buffers of the tree are freed, and the new ones go into its state.
-/

namespace ProverAsm.Bus.X64.Products.Round.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Transcript ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Two (stay_in eq_dec refused usize_fw word_nat shl4 zero_eval runs_few)
open ProverAsm.Bus.X64.Products.Begin (ofNat_word add64)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Gkr (Sorted LayerState coarsen)
open ProverAsm.Bus.X64.Products.Halve (hv)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

/-- The ranges of the steps lie in those of the fold. -/
theorem wr_self : ∀ t < 3, within (wr t) (wr t) = true := by decide

theorem wr_none : ∀ t < 3, within [] (wr t) = true := by decide

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l1 rst hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {t : Nat}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- The blocks of the tree that the fold frees. -/
@[expose] def oldV (b : TreeBufs) : Buf := ⟨b.vp, b.vcap⟩
@[expose, inherit_doc oldV] def oldO (b : TreeBufs) : Buf := ⟨b.op, b.ocap⟩

set_option maxHeartbeats 1000000 in
/-- **The folded tree is stored**, from 6056: the old buffers are freed and the new ones go into the state. The state was read at `m`. -/
theorem store_tree (H : Home') (hp : Placed productsCode k) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3) {m : MachineData} {b : TreeBufs} {s : Layer} {u : Array E} {c : E} {N : Nat} {q : BitVec 64} {V : Buf}
    (A : TreeStateAt m.dmem (gf m0 (tr t)) b s u 1) (hg : s.groups = #[]) (hA : Ag m.dmem st.data.dmem (gf m0 (tr t + 24)) 48) (hl : s.logicalRows = 2) (hlen : (coarsen s.ones 1).length < 2 ^ 64)
    (P : Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ ((q, 96) :: ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)))) σ' pv sp bytes st.data)
    (w0 : FW m0 st.data (tr t) b.vcap) (w1 : FW m0 st.data (tr t + 8) b.vp.toNat) (w72 : FW m0 st.data (tr t + 72) b.ocap) (w80 : FW m0 st.data (tr t + 80) b.op.toNat) (w96 : FW m0 st.data (tr t + 96) 2) (v96 : FW m0 st.data 96 4)
    (v0 : FW m0 st.data 1472 V.cap) (v1 : FW m0 st.data 1480 V.ptr.toNat) (v2 : FW m0 st.data 1488 (coarsen s.ones 1).length) (v1440 : FW m0 st.data 1440 (gf m0 (tr t + 72)).toNat) (v56 : FW m0 st.data 56 (104 * t)) (n0 : FW m0 st.data 2864 N) (n1 : FW m0 st.data 2880 N)
    (hqa : q ≠ 0 ∧ q.toNat % 8 = 0) (hV : V.ptr ≠ 0 ∧ V.ptr.toNat % 8 = 0 ∧ V.cap < 2 ^ 63 ∧ (coarsen s.ones 1).length ≤ V.cap) (hes : EsAt st.data.dmem q (ProverAsm.Model.Gkr.foldRowList s.values c 0)) (hra : RangesAt st.data.dmem V.ptr (coarsen s.ones 1))
    (hbx : reg st.data .rbx = gf m0 (tr t)) (h12 : reg st.data .r12 = q) (hpc : st.pc = Host.addrOf (k + 6056)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + if t = 2 then 2689 else 5485) → Path' (wr t) (l1 ++ (V.block 16 ++ ((q, 96) :: rst))) st.data lines (depth m0) l1 (V.block 16 ++ ((q, 96) :: rst)) σ'' pv sp bytes st'.data →
      TreeStateAt st'.data.dmem (gf m0 (tr t)) (foldBufs b q 4 V) (s.foldScalar 1 c) (foldStride 2 c u) 0 → (t < 2 → reg st'.data .rbx = BitVec.ofNat 64 (104 * (t + 1))) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrows := ProverAsm.Model.Gkr.rows_of_groups s hg
  have htr : tr t + 104 ≤ 3072 := by unfold tr; omega
  have nat : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ ofNat_word h
  have hnl := hlen
  have hVs := hV.2.2.1
  obtain ⟨-, cg, -, c72, c0, c96, cl⟩ := wr_state t ht
  have p1 : ((oldV b).block 24 ++ (V.block 16 ++ ((q, 96) :: ((oldO b).block 16 ++ rst)))).Perm (V.block 16 ++ ((q, 96) :: ((oldV b).block 24 ++ ((oldO b).block 16 ++ rst)))) := (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ List.perm_middle)
  have P7a := P.perm p1
  refine free_hdr H hp hfree hSr hop (free_ok t ht).1 (b := oldV b) (L := []) (hold := l1 ++ (V.block 16 ++ ((q, 96) :: ((oldO b).block 16 ++ rst))))
    (Path.start P7a.kept P7a.tr fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)) (fun _ h ↦ h) w0 w1 hbx hpc hs
    fun st8 σ8 hpc8 P8 f8 _ bx8 h128 hs8 ↦ ?_
  have y8 : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st.data o v → FW m0 st8.data o v := fun h1 h2 ↦ f8.word rfl h1 h2
  let vs8 : List (BitVec 64) := [0, 0, q, BitVec.ofNat 64 V.cap, V.ptr, BitVec.ofNat 64 (coarsen s.ones 1).length]
  have hrs8 : (atFold t).regions (ghosts m0 vs8) = frameReg m0 :: [] := rfl
  refine (P8.widen (L' := wr t) (wr_none t ht)).walk H (psIn g m0) hp (fold_ok t ht) (bs := [(672, 16)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs8 (fun _ h ↦ by cases h) .nil (hpc8.elim id id) ⟨bx8.trans (frame_ptr H hrs8 _).symm, h128.trans h12, trivial⟩
    (fs := [(96, .lit 4), (tr t + 96, .lit 2), (1472, .var 21), (1480, .var 22), (1488, .var 23)]) (ms := [])
    ⟨y8 (by decide) v96, y8 (by omega) w96, y8 (by decide) (by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat (by omega)]; exact v0), y8 (by decide) v1, y8 (by decide) (by show FW _ _ _ (BitVec.ofNat 64 _).toNat; rw [nat hnl]; exact v2), trivial⟩ trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs8
    ⟨fun st9 G9 hs9 hlv ↦ ?_, trivial⟩
  obtain ⟨P9, -⟩ := hlv rfl
  obtain ⟨-, f9, -, r9, x9, -⟩ := G9.live rfl
  have f9 : FrSame m0 [(672, 696), (tr t, tr t + 24), (tr t + 96, tr t + 104)] st8.data.dmem st9.data.dmem := f9
  have bx9 : reg st9.data .rbx = gf m0 (tr t) := r9.1.trans (frame_ptr H hrs8 _)
  have a72 : Ag st8.data.dmem st9.data.dmem (gf m0 (tr t + 72)) 24 := f9.ag c72 (by omega)
  have o72 : FW m0 st9.data (tr t + 72) b.ocap := Ag.word (y8 (by omega) w72) (a72.head (by omega))
  have o80 : FW m0 st9.data (tr t + 72 + 8) b.op.toNat := by
    have a := a72.part (o := 8) (k := 8) (by omega)
    rw [off, ← gf_add] at a
    exact Ag.word (y8 (by omega) w80) a
  have p2 : ((oldO b).block 16 ++ (V.block 16 ++ ((q, 96) :: rst))).Perm (V.block 16 ++ ((q, 96) :: ((oldO b).block 16 ++ rst))) := (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ List.perm_middle)
  have P9a := P9.perm p2
  refine free_hdr H hp hfree hSr hop (free_ok t ht).2 (b := oldO b) (L := []) (hold := l1 ++ (V.block 16 ++ ((q, 96) :: rst)))
    (Path.start P9a.kept P9a.tr fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)) (fun _ h ↦ h) o72 o80 bx9 (G9.stop _ rfl) hs9
    fun st10 σ10 hpc10 P10 _ _ _ _ hs10 ↦ ?_
  -- Both ways come to 5475.
  have last : ∀ st11 : MachineState, st11.pc = Host.addrOf (k + 5475) → Path' [] (l1 ++ (V.block 16 ++ ((q, 96) :: rst))) st9.data lines (depth m0) l1 (V.block 16 ++ ((q, 96) :: rst)) σ10 pv sp bytes st11.data → Reaches s0 st11 → Eventually (step1 Host.exe) R st11 := by
    intro st11 hpc11 P11 hs11
    have y11 : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st9.data o v → FW m0 st11.data o v := fun h1 h2 ↦ P11.frame.word rfl h1 h2
    have y9 : ∀ {o v : Nat}, o ∈ [56, 1440, 2864, 2880] → o + 8 ≤ 3072 → FW m0 st.data o v → FW m0 st11.data o v := fun h1 h2 h3 ↦ y11 h2 (f9.word (cl _ h1) h2 (y8 h2 h3))
    let vs11 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 V.cap, V.ptr, BitVec.ofNat 64 (coarsen s.ones 1).length, BitVec.ofNat 64 N]
    have hrs11 : (atEnd t).regions (ghosts m0 vs11) = frameReg m0 :: [] := rfl
    have hN : FW m0 st11.data 2864 (BitVec.ofNat 64 N).toNat ∧ FW m0 st11.data 2880 (BitVec.ofNat 64 N).toNat := by
      have hN : N < 2 ^ 64 := n0.2 ▸ wordOf_lt_pow _ _ 8
      rw [nat hN]
      exact ⟨y9 (by decide) (by decide) n0, y9 (by decide) (by decide) n1⟩
    -- The whole stretch, and the tree at its end.
    have leave : ∀ st12 : MachineState, FrSame m0 [(tr t + 72, tr t + 96)] st11.data.dmem st12.data.dmem → Path' (wr t) (l1 ++ (V.block 16 ++ ((q, 96) :: rst))) st11.data lines (depth m0) l1 (V.block 16 ++ ((q, 96) :: rst)) σ10 pv sp bytes st12.data →
        FW m0 st12.data (tr t + 72) (BitVec.ofNat 64 V.cap).toNat → FW m0 st12.data (tr t + 80) V.ptr.toNat → FW m0 st12.data (tr t + 88) (BitVec.ofNat 64 (coarsen s.ones 1).length).toNat →
        Path' (wr t) (l1 ++ (V.block 16 ++ ((q, 96) :: rst))) st.data lines (depth m0) l1 (V.block 16 ++ ((q, 96) :: rst)) σ10 pv sp bytes st12.data ∧ TreeStateAt st12.data.dmem (gf m0 (tr t)) (foldBufs b q 4 V) (s.foldScalar 1 c) (foldStride 2 c u) 0 := by
      intro st12 f12 P12 z72 z80 z88
      have hsub2 : ∀ x ∈ l1 ++ (V.block 16 ++ ((q, 96) :: rst)), x ∈ l1 ++ (V.block 16 ++ ((q, 96) :: ((oldO b).block 16 ++ rst))) := fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _
        ((List.mem_append.mp h).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ ((List.mem_cons.mp h).elim (fun e ↦ e ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      -- From 6072 to the end, and from the start.
      have T1 := (P11.widen (L' := wr t) (wr_none t ht)).join P12 (fun _ h ↦ h) (wr_self t ht)
      have T2 := (P9a.less hsub2).join T1 (fun _ h ↦ h) (wr_self t ht)
      refine ⟨T2, ?_⟩
      have y12 : ∀ {o v : Nat}, clear [(tr t + 72, tr t + 96)] o 8 = true → o + 8 ≤ 3072 → FW m0 st9.data o v → FW m0 st12.data o v := fun h1 h2 h3 ↦ f12.word h1 h2 (y11 h2 h3)
      have a0 : ∀ {o v : Nat}, o + 8 ≤ 24 → FW m0 st9.data (tr t + o) v → FW m0 st12.data (tr t + o) v := fun {o v} ho h ↦ by
        have := (f12.ag c0 (by omega)).part (o := o) (k := 8) (by omega)
        rw [off, ← gf_add] at this
        exact Ag.word (y11 (by omega) h) this
      rw [nat (by omega)] at z72
      rw [nat hnl] at z88
      obtain ⟨e1, e2, e3⟩ := ProverAsm.Model.Gkr.foldScalar_fields 1 c s
      have hval := last_values (c := c) A.ok hg A.stored 1
      have hrep := A.ok.rep
      rw [hrows] at hrep
      have es12 : EsAt st12.data.dmem q (s.foldScalar 1 c).values.toList := by
        rw [hval]
        refine Ag.es hes fun i hi ↦ ?_
        rw [show (ProverAsm.Model.Gkr.foldRowList s.values c 0).length = 4 from rfl] at hi
        exact (T2.own (q, 96) ((hsub2 _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))) |> fun _ ↦ List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) _ (ProverAsm.Bus.X64.LayoutTables.Clone.inRange_add (n := 96) (by omega)))
      refine fold_state A hg e1 e2 e3 (ProverAsm.Model.Gkr.foldScalar_rep 1 c s hrep A.ok.sorted (by omega)) ⟨by rw [← Array.length_toList, hval]; rfl, by decide, by decide⟩ hqa hV
        (a0 (o := 0) (by decide) x9.1) (a0 (by decide) x9.2.1) (a0 (by decide) x9.2.2.1) z72 z80 z88 (by rw [hl]; exact y12 c96 (by omega) x9.2.2.2.1) (fun i hi ↦ (T2.frame.ag cg (by omega) i hi).trans (hA i hi)) es12 ?_
      exact Ag.ranges hra (Buf.ag (b := V) (z := 16) (T2.own.sub fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) (fun _ h ↦ h) hV.2.2.2)
    have hfs : AllOf (fun x : Nat × Sym ↦ FW m0 st11.data x.1 (x.2.eval ((atEnd t).envAt k (ghosts m0 vs11) st11.data)).toNat) [(672, .var 20), (680, .var 21), (688, .var 22), (1440, at0 (tr t + 72)), (56, .lit (104 * t)), (2864, .var 23), (2880, .var 23)] := by
      refine ⟨y11 (by decide) x9.2.2.2.2.1, y11 (by decide) x9.2.2.2.2.2.1, y11 (by decide) x9.2.2.2.2.2.2.1, ?_, ?_, hN.1, hN.2, trivial⟩
      · show FW _ _ _ ((at0 (tr t + 72)).eval _).toNat
        rw [show (at0 (tr t + 72)).eval _ = gf m0 (tr t + 72) from frame_ptr H hrs11 _]
        exact y9 (o := 1440) (by decide) (by decide) v1440
      · show FW _ _ _ (BitVec.ofNat 64 _).toNat
        rw [nat (by omega)]
        exact y9 (o := 56) (by decide) (by decide) v56
    have P11s : Path' (wr t) (l1 ++ (V.block 16 ++ ((q, 96) :: rst))) st11.data lines (depth m0) l1 (V.block 16 ++ ((q, 96) :: rst)) σ10 pv sp bytes st11.data := Path.start P11.kept P11.tr fun _ h ↦ h
    by_cases h2 : t = 2
    · subst h2
      refine P11s.walk H (psIn g m0) hp done_ok (bs := [(672, 16)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs11 (fun _ h ↦ by cases h) .nil hpc11 trivial hfs (ms := []) trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) hs11
        ⟨fun st12 G12 _ _ ↦ ?_, fun st12 G12 hs12 hlv ↦ ?_, trivial⟩
      · simp only [wDone, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> cases hp'
      · have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 N)) = true := G12.conds.1
        have h2 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 N) = true := decide_eq_true rfl
        rw [h2] at h1
        cases h1
      obtain ⟨P12, -⟩ := hlv rfl
      obtain ⟨-, f12, -, -, x12, -⟩ := G12.live rfl
      obtain ⟨a, b'⟩ := leave st12 f12 P12 x12.1 x12.2.1 x12.2.2.1
      exact cont st12 _ (G12.stop _ rfl) a b' (fun h ↦ absurd h (by decide)) hs12
    · refine P11s.walk H (psIn g m0) hp (next_ok t (by omega)) (bs := [(672, 16)]) ⟨rfl, rfl, rfl, rfl, by decide⟩ hrs11 (fun _ h ↦ by cases h) .nil hpc11 trivial hfs (ms := []) trivial trivial trivial (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) hs11
        ⟨fun st12 G12 hs12 hlv ↦ ?_, trivial⟩
      · rw [List.mem_singleton.mp hw] at hp'; cases hp'
      obtain ⟨P12, -⟩ := hlv rfl
      obtain ⟨-, f12, -, r12, x12, -⟩ := G12.live rfl
      obtain ⟨a, b'⟩ := leave st12 f12 P12 x12.1 x12.2.1 x12.2.2.1
      exact cont st12 _ (by rw [ite_eq_right h2]; exact G12.stop _ rfl) a b' (fun _ ↦ r12.1) hs12
  rcases hpc10 with hpc10 | hpc10
  · exact last st10 hpc10 P10 hs10
  · have hrs10 : atJump.regions (ghosts m0 []) = frameReg m0 :: [] := rfl
    refine P10.walk H (psIn g m0) hp jump_ok (bs := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrs10 (fun _ h ↦ by cases h) .nil hpc10 trivial (fs := []) (ms := []) trivial trivial trivial trivial (c := (0, 0)) (.inl rfl)
      (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs10 ⟨fun st11 G11 hs11 hlv ↦ ?_, trivial⟩
    exact last st11 (G11.stop _ rfl) (hlv rfl).1 hs11

end

#guard_axioms store_tree

end ProverAsm.Bus.X64.Products.Round.Last
