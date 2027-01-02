module

public import ProverAsm.Bus.X64.Balance.Trees.Enter
public import ProverAsm.Bus.X64.Balance.Trees.Pre
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Balance.Runs.GrpStart
import ProverAsm.Bus.X64.Sort.IpnRange.Closed
import ProverAsm.Bus.X64.TableInputs.Powers
import ProverAsm.Model.End.WitnessFits
import ProverAsm.Heavy

/-!
# The trees of `prove_balance`, from the serial pass to the product trees' call (x86-64)

`leaves_products`: from 3089, where all levels are filled, the run comes to the entry of `prove_products_with` with the three trees of the specification's leaves (`AtProducts`), or an allocation was refused. `busDepth_le`: the trees are at most 37 deep.
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Contract.Bus.Callees (SlotsAt)
open ProverAsm.Model.Bus.Stages (BusState busDepth sideLeaves)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- **The callee's arguments**: the three trees of the specification's leaves, and the transcript after the draws. -/
def prodArgs (c : Call) (V : Lev) (s : BusState) (sp : Sponge) (O : Nat → BitVec 64 × Nat) : ProductsArgs where
  D := busDepth c.a.L
  P := sideLeaves c.a.L c.a.colsA s.w s.beta
  leaves := fun t ↦ leavesM c.a s t
  bufs := fun t ↦ ⟨(V 0 t, capT c s 0 t), (V 1 t, capT c s 1 t), (V 2 t, capT c s 2 t), O t⟩
  ps := { c.a.ps with sponge := sp }

/-- **The clause that the state does not give**: each worker's scratch is off the callee's stack, also the address of an empty line, of which the runtime's contracts say nothing. -/
def LinesOff [Kraken.Labels] (c : Call) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop := ∀ r ∈ Scratches.regions { c.sc with lines := lines } c.T, OffStack m (c.S - 2464) r.1 r.2

end

public section

/-- **The depth of an admitted layout's trees**: at most 66 blocks of at most `2^30` rows, and one row more. -/
theorem busDepth_le {L : Layout} (h : LayoutBounded L) : busDepth L ≤ 37 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have h1 : L.logMemory ≤ 30 := h1
  have h2 : L.logBytecode ≤ 30 := h2
  rw [busDepth_eq]
  refine (ProverAsm.Model.End.log2Ceil_le_iff _ _).mpr ?_
  have e1 : 2 ^ L.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h1
  have e2 : 2 ^ L.logBytecode ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h2
  have e3 : (L.push.map fun b ↦ 2 ^ b.logRows).sum ≤ (L.push.map fun _ ↦ 2 ^ 30).sum := sum_le_sum _ _ _ fun b hb ↦
    Nat.pow_le_pow_right (by decide) (show b.logRows ≤ 30 from h3 b (List.mem_append_left _ (List.mem_append_left _ hb)))
  rw [const_sum] at e3
  have e4 : L.push.length ≤ 64 := h4
  unfold pushTotal
  omega

theorem vb_filter {n : Nat} {b : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} (hn : 0 < n) : ((b.1, n * b.2) :: l).filter (fun r ↦ 0 < r.2) = vb n b ++ l.filter fun r ↦ 0 < r.2 := by
  unfold vb
  by_cases h : b.2 = 0
  · rw [ite_eq_left h, List.nil_append]
    exact List.filter_cons_of_neg (by simp [h])
  · rw [ite_eq_right h, List.singleton_append]
    exact List.filter_cons_of_pos (decide_eq_true (Nat.mul_pos hn (Nat.pos_of_ne_zero h)))

/-- The blocks of the trees are those of the levels and of the ranges. -/
theorem taken_perm {c : Call} {V : Lev} {s : BusState} {sp : Sponge} {O : Nat → BitVec 64 × Nat} : (prodArgs c V s sp O).taken.Perm (levBlocks V (levels2 c.a s) ++ (List.range 3).flatMap fun i ↦ vb 16 (O i)) := by
  have hb : ∀ t : Fin 3, ((prodArgs c V s sp O).bufs t).blocks = vb 24 (V 0 t, capT c s 0 t) ++ (vb 24 (V 1 t, capT c s 1 t) ++ (vb 24 (V 2 t, capT c s 2 t) ++ (vb 16 (O t) ++ []))) := fun t ↦ by
    unfold LeavesBufs.blocks
    rw [vb_filter (by decide), vb_filter (by decide), vb_filter (by decide), vb_filter (by decide)]
    rfl
  unfold ProductsArgs.taken levBlocks
  simp only [hb, show List.finRange 3 = [0, 1, 2] from rfl, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil]
  refine List.perm_iff_count.mpr fun x ↦ ?_
  simp only [List.count_append, List.count_nil, capT, show ((0 : Fin 3) : Nat) = 0 from rfl, show ((1 : Fin 3) : Nat) = 1 from rfl, show ((2 : Fin 3) : Nat) = 2 from rfl]
  omega

/-- **Slots that are all written hold their scalars.** -/
theorem es_of_slots {d : DataMem} {p : BitVec 64} {xs : Array (Option E)} (h : SlotsAt d p xs) (hx : ((scal xs).map some).toArray = xs) : ProverAsm.Statement.Bus.EsAt d p (scal xs) := by
  obtain ⟨h1, -, h3⟩ := h
  have hl := scal_length xs
  refine ProverAsm.Bus.X64.TableInputs.esAt_of_elems (by rw [hl]; exact h1) fun i hi ↦ ⟨?_, ?_⟩
  · have e : (p + BitVec.ofNat 64 (24 * i)).toNat = p.toNat + 24 * i ∨ True := .inr trivial
    unfold NoWrap at h1 ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    simp only [List.length_cons, List.length_nil]
    omega
  · have hi' : i < xs.size := hl ▸ hi
    have := h3 i hi' (scal xs)[i] (by
      have : ((scal xs).map some).toArray[i]'(by simpa using hi) = some (scal xs)[i] := by simp
      rw [← this]
      congr 1
      exact hx.symm)
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using this

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k Sr : Nat} {m0 : MachineData}

/-- **The callee's entry, from the state behind the last side.** -/
theorem atProducts_of (hE : AtEntry c) (hS : 2464 ≤ c.S) (hroots : HonestRoots) {σ0 : RtState} (h : Tr c F B V G ts s sp O 3 [] σ0 lines m0) (ha : AtEnter k c F V s O lines σ' m0 st) (hOff : LinesOff c lines st.data) :
    AtProducts k c F (prodArgs c V s sp O) s sp σ' lines st := by
  obtain ⟨hpc, hback, hb, hst, hcp, r1, r2, r3⟩ := ha
  have hh := hE.call.honest
  have inP : ∀ {x}, x ∈ c.a.ps.heap.blocks ++ F.blocks c.a → x ∈ ownP c F V s O := fun h ↦ List.mem_append_left _ h
  have levP : ∀ {n i : Nat}, n < 3 → i < 3 → (V n i, 24 * capT c s n i) ∈ ownP c F V s O := fun {n i} hn hi ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hn, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by
    have h0 : 0 < levCap (levels2 c.a s) n i := capT_pos hn
    exact vb_mem (sz := 24) (b := (V n i, levCap (levels2 c.a s) n i)) (by simp only; omega)⟩⟩))
  have onP : ∀ {i}, i < 3 → ∀ x ∈ vb 16 (O i), x ∈ ownP c F V s O := fun hi x hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hi, hx⟩))
  have rd : ∀ {x}, x ∈ ownP c F V s O → x ∈ psRegion c :: ownP c F V s O := List.mem_cons_of_mem _
  have hF : ∀ b ∈ F.blocks c.a, b ∈ psRegion c :: ownP c F V s O := fun b hb ↦ rd (inP (List.mem_append_right _ hb))
  have hperm : (c.a.ps.heap.blocks ++ F.blocks c.a ++ (prodArgs c V s sp O).taken).Perm (ownP c F V s O) := taken_perm.append_left _
  have hb' := Body.perm hb hperm
  have hsent : Sent c c.a.ps.heap.proof sp [] σ' st.data := sent_keep h.base.sent hb hst.own List.mem_cons_self fun b hb ↦ ⟨rd (inP (List.mem_append_left _ hb)), inP (List.mem_append_left _ hb)⟩
  have hlenD := (lenOf_fit (s := s) hh (show 0 < 3 by decide)).2
  have hv0 : (leavesM c.a s 0).values.length = lenOf c.a s 0 := by
    show (scal (treeM c.a s 0).values).length = _
    rw [scal_length]
    exact (congrArg Array.size (tree_vals c.a s 0)).trans (valsM_size c.a s 0)
  have hsz := h.base.sides
  obtain ⟨-, -, -, hw16⟩ := hsz.weights 0 (by decide)
  have hw16 : s.w.length = 16 := hw16
  have hlv : ∀ t : Fin 3, LeavesAt st.data.dmem (off (bf c.m0 272) (leavesBytes * t.val)) ((prodArgs c V s sp O).bufs t) ((prodArgs c V s sp O).leaves t) ∧ LeavesOf ((prodArgs c V s sp O).P t) (prodArgs c V s sp O).D ((prodArgs c V s sp O).leaves t) := fun t ↦ by
    refine ⟨?_, leavesOf_tree hh t⟩
    have ht := t.isLt
    obtain ⟨a1, a2, a3, a4⟩ := h.done t ht
    obtain ⟨⟨o1, o2⟩, o3, o4⟩ := h.ones t ht
    have us : ∀ {o v : Nat}, FW c st.data o v → UsizeAt st.data.dmem (bf c.m0 o) v := fun h ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h (h.2 ▸ wordOf_lt_pow _ _ 8)
    have cp : ∀ {o v : Nat} (j : Nat), FW c m0 o v → o = 1392 + j → j + 8 ≤ 288 → UsizeAt st.data.dmem (bf c.m0 (272 + j)) v := fun j h e hj ↦ us (hcp j _ hj (e ▸ h))
    have lev : ∀ n < 3, (ProverAsm.Statement.Bus.VecEAt st.data.dmem (off (off (bf c.m0 272) (leavesBytes * t.val)) (24 * n)) (V n t) (scal (levelAt (levels2 c.a s) n t))) ∧ UsizeAt st.data.dmem (off (off (bf c.m0 272) (leavesBytes * t.val)) (24 * n)) (capT c s n t) := fun n hn ↦ by
      obtain ⟨b1, b2, b3⟩ := a1 n hn
      obtain ⟨p1, p2⟩ := h.ptrs n hn t ht
      have e1 : off (off (bf c.m0 272) (leavesBytes * t.val)) (24 * n) = bf c.m0 (272 + (96 * t.val + 24 * n)) := by rw [off_off, bf_off]
      have q1 := cp (96 * t.val + 24 * n) b1 (by omega) (by omega)
      have q2 := cp (96 * t.val + 24 * n + 8) b2 (by omega) (by omega)
      have q3 := cp (96 * t.val + 24 * n + 16) b3 (by omega) (by omega)
      have hc := (h.cap_lt hn ht).1
      rw [e1]
      refine ⟨⟨⟨_, q1, by rw [bf_off]; exact q2, by rw [bf_off, scal_length]; exact q3, by rw [scal_length]; exact siz_capT, by omega, p1, p2⟩, es_of_slots (slotsAt_keep (h.slots n hn t ht) (hst.held (.inr ⟨_, rd (levP hn ht), rfl, Nat.mul_le_mul_left _ siz_capT⟩))) (levels2_scal hn)⟩, q1⟩
    have l0 := lev 0 (by decide)
    rw [Nat.mul_zero, show ∀ p : BitVec 64, off p 0 = p from fun p ↦ BitVec.add_zero p] at l0
    refine ⟨l0, lev 1 (by decide), lev 2 (by decide), ?_⟩
    have e1 : off (off (bf c.m0 272) (leavesBytes * t.val)) 72 = bf c.m0 (272 + (96 * t.val + 72)) := by rw [off_off, bf_off]
    have q1 := cp (96 * t.val + 72) a2 (by omega) (by omega)
    have q2 := cp (96 * t.val + 80) a3 (by omega) (by omega)
    have q3 := cp (96 * t.val + 88) a4 (by omega) (by omega)
    rw [e1]
    exact ⟨⟨_, q1, by rw [bf_off]; exact q2, by rw [bf_off]; exact q3, o1, o3, o4.1, o4.2⟩, q1, rangesAt_keep o2 (hst.held (held_vb (fun x hx ↦ rd (onP ht x hx)) o1))⟩
  have hsub : ∀ x ∈ c.a.ps.heap.blocks ++ (prodArgs c V s sp O).taken, x ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ (prodArgs c V s sp O).taken := fun x hx ↦ (List.mem_append.mp hx).elim (fun hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)) fun hx ↦ List.mem_append_right _ hx
  have hnd : (c.a.ps.heap.blocks ++ (prodArgs c V s sp O).taken).Nodup := (own_nodup hb'.call).sublist ((List.sublist_append_left _ _).append (List.Sublist.refl _))
  exact {
    pc := hpc
    back := hback
    body := hb'
    sent := hsent
    drawn := h.base.drawn
    words0 := h.base.words0.keep hE h.base.body hb hst rfl fun b hb ↦ hF b (List.mem_cons_of_mem _ hb)
    wordsP := h.base.wordsP.keep hst rfl
    sides := h.base.sides.keep hst rfl (hF _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))) (hF _ List.mem_cons_self)
    nPub := hst.fw h.blocks.nPub rfl (by omega)
    call := products_call hE hb' hS rfl hsent hsub hnd r1 r2 r3 hlv (by rw [show (prodArgs c V s sp O).leaves 0 = leavesM c.a s 0 from rfl, hv0]; exact hlenD.symm) (hroots _ _ hh _ _ hw16) (fun t ↦ ones_le hh t) hOff
    depth := ⟨rfl, busDepth_pos _⟩
    leaves := rfl
    ps := rfl
    rdi := r1
    rsi := r2
    rdx := r3 }

/-- **The sort of a side's ranges**, from the placed code. -/
theorem range_sorts {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) : RangeSorts c.rt (S0 + 15296) := fun _ hx σ ↦
  (ProverAsm.Bus.X64.Sort.IpnRange.ipnsort_few ⟨placed_at hB (d := 0) (i := 9) rfl rfl, placed_at hB (d := 0) (i := 13) rfl rfl, placed_at hB (d := 0) (i := 11) rfl rfl, placed_at hB (d := 0) (i := 12) rfl rfl, placed_at hB (d := 0) (i := 10) rfl rfl⟩ (by omega) c.rt hx σ).spec

/-- **From the serial pass to the product trees' call** (3089 to 3466): the run comes to `prove_products_with` with the three trees of the specification's leaves, or an allocation was refused. That the state is `AtProducts` needs `LinesOff` there, the one clause of `ProductsPre` that is open. -/
theorem leaves_products {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed code k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hroots : HonestRoots)
    (hpc : st.pc = Host.addrOf (k + 3089)) (h : AtLeaves c F B V G ts s sp σ' lines st.data) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ ∃ O σ'', (LinesOff c lines st'.data → AtProducts k c F (prodArgs c V s sp O) s sp σ'' lines st') ∧ Reaches s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  obtain ⟨_, hpr⟩ := placed_at hB (d := 10) (i := 47) rfl rfl
  obtain ⟨_, hpg⟩ := placed_at hB (d := 10) (i := 13) rfl rfl
  obtain ⟨-, -, hcpy, -, -, -, hmal, -, hre, -, hfree, -⟩ := hB.contracts.1
  obtain ⟨_, hpd⟩ : ∃ k', Placed ProverX64V3Clmul.Field.Gf264x3F192Enumerate.code k' := placed_at hB (d := 3) (i := 9) rfl rfl
  refine (trees_start (O := fun _ ↦ (8, 0)) hp hE (by omega) hpc h hr).bind fun st1 ⟨h1, r1⟩ ↦ ?_
  refine (sides_run hp hE (Sr := S0 + 15296) (by omega) (leafJob_allocs hB.list) hpr hpg (hmal.up (by omega)) (hre.up (by omega)) (range_sorts hB) _ 0 _ st1 (Nat.le_refl _) h1 r1).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨O, h2, r2⟩
  · exact .done _ (.inl h2)
  obtain ⟨⟨σ2, h3⟩, hpc2⟩ := h2
  exact (enter_products hp hE (by omega) (by omega) hfree hcpy hpd ⟨⟨σ2, h3⟩, hpc2⟩ r2).mono fun st3 ⟨⟨σ3, h4⟩, r3⟩ ↦ .inr ⟨O, σ3, atProducts_of hE (by omega) hroots h3 h4, r3⟩

end

#guard_axioms busDepth_le
#guard_axioms taken_perm
#guard_axioms atProducts_of
#guard_axioms leaves_products

end

end ProverAsm.Bus.X64.Balance.Trees
