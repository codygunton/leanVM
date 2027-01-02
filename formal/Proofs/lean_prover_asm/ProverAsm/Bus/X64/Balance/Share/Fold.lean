module

public import ProverAsm.Bus.X64.Balance.Share.Kit
public import ProverAsm.Bus.X64.Balance.Send
public import ProverAsm.Bus.X64.BalanceCallees.FoldHole
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# A table of the bytecode's share is folded at the challenge (directives 5856 and 5868)

`fold_call`: the walk to the call of `Vec::from_iter` and the call. The code makes the iterator at `272` and the new `Vec` at `736` or `976`.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus.BalanceCallees (foldHalvesLabel foldHalvesTables FoldHalvesPre FoldHalvesPost)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

public section

/-- The end of a table of `2 n` elements, as the code computes it. -/
theorem table_end (b : BitVec 64) (n : Nat) : BinOp.apply .add .W64 b (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = b + BitVec.ofNat 64 (48 * n) := by
  have e1 : ∀ x y : BitVec 64, BinOp.apply .add .W64 x y = x + y := fun x y ↦ by simp [BinOp.apply, low, ext]
  have e2 : ∀ x y : BitVec 64, BinOp.apply .mul .W64 x y = x * y := fun x y ↦ by simp [BinOp.apply, low, ext]
  rw [ProverAsm.Bus.X64.ProductsInto.Kernel.shl64 _ (by decide), e1, e1, e2, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul]
  congr 2
  omega

section
variable [Host] {k : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8}
  {X : List (BitVec 64 × Nat)} {S0 Sw : Nat} {offS : Nat}

/-- **A table `t` at `b` is folded at `y`**: directives `i` to `ret`. `o` is the slot of the half of its size, `res` the new `Vec`'s, `v` the ghost that the walk's template has for `b`. -/
theorem fold_call (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : Ctx c F z Fs Cs pv s sp bytes σ' lines X st.data) (hr : Reaches s0 st)
    {i o ret res v : Nat} {S1 : SState} (hpc : st.pc = Host.addrOf (k + i)) {r15 rbx : BitVec 64} (h15 : reg st.data .r15 = r15) (hbx : reg st.data .rbx = rbx)
    (hw : run balanceCode Share.jt Share.cuts (Share.tmpl i [(.r15, .var 21), (.rbx, .var 22)] [fw o (.var 23)] [] [] [] [] [] [] ret).i (Share.tmpl i [(.r15, .var 21), (.rbx, .var 22)] [fw o (.var 23)] [] [] [] [] [] [] ret).S =
      some [⟨[], S1, .call foldHalvesLabel ret⟩])
    (hck : (S1.reg .rsp == some (.ptr 0 ((0 : Nat) : Int)) && S1.reg .rdi == some (.ptr 0 ((res + 8 : Nat) : Int)) && S1.reg .rsi == some (.ptr 0 280) && writesWithin S1 [(0, 0, 8), (0, 280, 304)] &&
      hasWord (Share.tmpl i [(.r15, .var 21), (.rbx, .var 22)] [fw o (.var 23)] [] [] [] [] [] [] ret) S1 0 (272 + 8) (.var v) &&
      hasWord (Share.tmpl i [(.r15, .var 21), (.rbx, .var 22)] [fw o (.var 23)] [] [] [] [] [] [] ret) S1 0 (280 + 8) (.bin .add .W64 (.var v) (.bin .shl .W64 (.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 23) (.lit 2))) (.lit 4))) && ([Reg64.rbp, .r12, .r13, .r14].all fun r ↦ S1.reg r == some (.reg r)) && S1.reg .r15 == some (.var 21) && S1.reg .rbx == some (.var 22) &&
      hasWord (Share.tmpl i [(.r15, .var 21), (.rbx, .var 22)] [fw o (.var 23)] [] [] [] [] [] [] ret) S1 0 (288 + 8) (.ptr 0 904)) = true)
    (hres : res = 736 ∨ res = 976) {b : BitVec 64} (hv : (v = 21 ∧ b = r15) ∨ (v = 22 ∧ b = rbx)) {t : Array E} {n : Nat} {y : E} (hn : t.size = 2 * n) (hn0 : 0 < n) (hb : (b, 24 * t.size) ∈ X) (ht : EsAt st.data.dmem b t.toList)
    (hho : FW c st.data o n) (hy : BytesAt st.data.dmem (bf c.m0 896) y.toBytes) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + ret) ∧ ∃ p σ'', Ctx c F z Fs Cs pv s sp bytes σ'' lines (X ++ [(p, 24 * n)]) st'.data ∧ FW c st'.data res n ∧ FW c st'.data (res + 8) p.toNat ∧ FW c st'.data (res + 16) n ∧
      EsAt st'.data.dmem p (foldHalves y t).toList ∧ Stay c [(272, 296), (res, res + 24)] X st.data st'.data ∧ ∀ r, calleeSaved r = true → r ≠ .rsp → reg st'.data r = reg st.data r) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  have H := hE.home
  have hA := hE.args
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, and_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, k1, k2, k3, k4⟩, k5⟩, k6⟩, c7⟩ := hck
  have hres' : res + 24 ≤ 1000 ∧ 736 ≤ res := by omega
  have hbX : (b, 24 * t.size) ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X) := List.mem_append_right _ (List.mem_append_right _ hb)
  obtain ⟨-, l2, -, l4, -, -⟩ := own_live h.body.call hbX
  have l4 : 24 * t.size < 2 ^ 63 := Nat.lt_trans l4 (by decide)
  let vs : List (BitVec 64) := [0, 0, 0, r15, rbx, BitVec.ofNat 64 n]
  have hrs : (Share.tmpl i [(.r15, .var 21), (.rbx, .var 22)] [fw o (.var 23)] [] [] [] [] [] [] ret).regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [] := rfl
  refine h.body.go (vs := vs) hE hS2 hp hw hrs trivial .nil hpc ⟨h.body.call.rsp.trans (body_rsp 2456), h15, hbx, trivial⟩ ⟨⟨rfl, fwin hho (BackWalks.ofNat_lt (by omega))⟩, trivial⟩ trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨fun st1 hl hrl ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3⟩ := h.leaf (wb := []) (bs := X) (δ' := 8) hE hS2 hrs trivial .nil hl c1 rfl c4 (fun p hp ↦ .inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide)) (fun b hb ↦ by cases hb)
    fun b hb ↦ ⟨hb, List.not_mem_nil⟩
  have hk1 := g1.call
  have slotE : ∀ o : Nat, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval ((Share.tmpl i [(.r15, .var 21), (.rbx, .var 22)] [fw o (.var 23)] [] [] [] [] [] [] ret).envAt k (ghosts c.m0 2456 vs) st.data) = bf c.m0 o := fun o ↦ by
    show (frameReg c.m0 2456 64).1 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]
    exact frame_slot (F := 2456) o
  have hdi : reg st1.data .rdi = bf c.m0 res := (tmpl_reg (st := st) hl c2).trans (slotE res)
  have hsi : reg st1.data .rsi = bf c.m0 272 := (tmpl_reg (st := st) hl c3).trans (slotE 272)
  have hvb : ghosts c.m0 2456 vs v = b := by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have w0 : FW c st1.data 272 b.toNat := fwout hrs hl c5 (congrArg BitVec.toNat hvb)
  have w1 : FW c st1.data 280 (b.toNat + 24 * t.toList.length) := fwout hrs hl c6 (by
    show (BinOp.apply .add .W64 (ghosts c.m0 2456 vs v) _).toNat = _
    rw [hvb]
    unfold NoWrap at l2
    have l2 : b.toNat + 24 * t.size ≤ 2 ^ 64 := l2
    have l6 : b.toNat + 24 * t.size < 2 ^ 64 := (own_live h.body.call hbX).2.2.2.2.2
    refine (congrArg BitVec.toNat (table_end b n)).trans ?_
    rw [toNat_add_ofNat _ _ (by omega), Array.length_toList]
    omega)
  have w2 : FW c st1.data 288 (bf c.m0 896).toNat := fwout hrs hl c7 (congrArg BitVec.toNat (slotE 896))
  have hw1 : ∀ {o v : Nat}, FW c st1.data o v → UsizeAt st1.data.dmem (bf c.m0 o) v := fun h ↦ usizeAt_of_wordAt h (BackWalks.word_lt h)
  have hbt : Eqs st.data.dmem st1.data.dmem b (24 * t.toList.length) := Eqs.ofOwn g3.own (by rw [Array.length_toList]; exact .inr ⟨_, List.mem_append_right _ (List.mem_append_right _ hb), rfl, le_rfl⟩)
  have hy1 : BytesAt st1.data.dmem (bf c.m0 896) y.toBytes := (g3.eqs (o := 896) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hy
  have hrsp1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2464 := hk1.rsp
  have bn : ∀ o < 2528, (bf c.m0 o).toNat = (rspOf c.m0).toNat - 2456 + o := fun o ho ↦ bf_nat hE (by omega) ho
  have hwr := hA.wrap
  have hH := H.rsp
  have nw : ∀ o, o + 24 ≤ 2528 → NoWrap (bf c.m0 o) 24 := fun o ho ↦ by
    unfold NoWrap
    rw [bn o (by omega)]
    clear * - hwr hH hS2 ho
    omega
  -- What is lent.
  have fl : ∀ o, o + 24 ≤ 2408 → ∀ q, InRange (bf c.m0 o) 24 q → Mine c.S (balancePs c.m0) (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) c.m0 q ∧ ¬ scratchRet st1.data (c.S - 2464) q := fun o ho q hq ↦ ⟨.inl (mine_frame hE (by omega) ho hq), fun hx ↦ by
    have h1 := bf_range hE (by omega) (by omega) hq
    have h2 := H.stk.mp (hk1.callee_ret (Sr := c.S - 2464) H (by decide) (by omega) hx)
    unfold scratchRet at hx
    have h3 := H.sub (n := 2464) hS2
    have h4 := H.sub (n := c.S) le_rfl
    have e : rspOf st1.data - BitVec.ofNat 64 (c.S - 2464) = rspOf c.m0 - BitVec.ofNat 64 c.S := by
      apply BitVec.eq_of_toNat_eq
      rw [hrsp1, sub_nat _ _ (by rw [h3]; omega), h3, h4]
      omega
    rw [e, inRange_iff (by rw [h4]; omega), h4] at hx
    omega⟩
  have hL : Lent c.S (c.S - 2464) (balancePs c.m0) (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) c.m0 st1.data [(bf c.m0 res, 24), (bf c.m0 272, 24), (b, 24 * t.toList.length), (bf c.m0 896, 24)] := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨nw res (by omega), fl res (by omega)⟩
    · exact ⟨nw 272 (by decide), fl 272 (by decide)⟩
    · rw [Array.length_toList]
      exact ⟨l2, fun q hq ↦ ⟨.inr (.inr ⟨_, hbX, hq⟩), fun hx ↦ hk1.own_stk H hbX hq (stk_ret H (hk1.callee_ret H (by decide) (by omega) hx))⟩⟩
    · exact ⟨nw 896 (by decide), fl 896 (by decide)⟩
  have ap : ∀ o o', o + 24 ≤ 2408 → o' + 24 ≤ 2408 → (o + 24 ≤ o' ∨ o' + 24 ≤ o) → Apart (bf c.m0 o) 24 (bf c.m0 o') 24 := fun o o' h1 h2 h3 ↦ by
    unfold Apart
    rw [bn o (by omega), bn o' (by omega)]
    clear * - h3
    omega
  have hbS := own_seen H hA hk1 hbX le_rfl (by show 0 < 24 * t.size; omega)
  have fb : ∀ o, o + 24 ≤ 2408 → ∀ q, InRange (bf c.m0 o) 24 q → ¬ InRange b (24 * t.size) q := fun o ho q hq hq' ↦ hbS.stack q hq' (stk_ret H (mine_frame hE (by omega) ho hq).1)
  have ab : ∀ o, o + 24 ≤ 2408 → Apart (bf c.m0 o) 24 b (24 * t.toList.length) := fun o ho ↦ by
    rw [Array.length_toList]
    exact Fragment.apart_of_disjoint (by decide) (by omega) (nw o (by omega)) l2 (fb o ho)
  have hpw : ([(bf c.m0 res, 24), (bf c.m0 272, 24), (b, 24 * t.toList.length), (bf c.m0 896, 24)] : List (BitVec 64 × Nat)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ap res 272 (by omega) (by decide) (by omega)
      · exact ab res (by omega)
      · exact ap res 896 (by omega) (by decide) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ab 272 (by decide)
      · exact ap 272 896 (by decide) (by decide) (by decide)
    · rw [List.mem_singleton.mp hr]
      have := ab 896 (by decide)
      show Apart b (24 * t.toList.length) (bf c.m0 896) 24
      unfold Apart at this ⊢
      clear * - this
      omega
  have hpos : ∀ r ∈ ([(bf c.m0 res, 24), (bf c.m0 272, 24), (b, 24 * t.toList.length), (bf c.m0 896, 24)] : List (BitVec 64 × Nat)), r.2 = 0 → False := fun r hr h0 ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · cases h0
    · cases h0
    · rw [Array.length_toList] at h0
      have h0 : 24 * t.size = 0 := h0
      omega
    · cases h0
  have hreg : Regions σ' st1.data (c.S - 2464) [(bf c.m0 res, 24), (bf c.m0 272, 24), (b, 24 * t.toList.length), (bf c.m0 896, 24)] := Lent.regions H hk1 (by omega) (by decide) (by omega) hL (fun r hr h0 ↦ (hpos r hr h0).elim) hpw
  -- The callee's table.
  have hmem : ((".LCPI385_0", reduceNibbles) : Label × List UInt8) ∈ balanceRodata := by simp [balanceRodata]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨htab, -⟩, -⟩ := hE.call.pre
  have hT0 : TablesAt c.m0 c.S foldHalvesTables := fun t ht ↦ by
    obtain rfl := List.mem_singleton.mp ht
    exact htab _ hmem
  obtain ⟨R, -⟩ := hE.roAt (r := ((Kraken.label! ".LCPI385_0").toBitVec, 16)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem, rfl⟩))) (htab _ hmem).2.1
  have hT := RoAt.tablesAt (ts := foldHalvesTables) H hk1 R (Sr := c.S - 2464) (by decide) (by omega) hT0
  have hP : FoldHalvesPre c.rt (c.S - 2464) σ' t.toList y b (bf c.m0 896) st1.data := by
    refine ⟨hk1.rtPre H (by decide) (by omega), hk1.rule H (by decide) (by omega), hT, fun t ht i hi ↦ (R.now H hk1 ⟨t, ht, inRange_lt' hi⟩).2.2.1, fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbt.es ht, ?_, ?_⟩
    · obtain rfl := List.mem_singleton.mp ht
      rw [hdi]
      refine Fragment.apart_of_disjoint (by decide) (by decide) (nw res (by omega)) (htab _ hmem).2.2.1 fun q hq hq' ↦ Lent.ro H hk1 hL R ⟨_, List.mem_cons_self, hq⟩ ⟨_, List.mem_singleton_self _, hq'⟩
    · rw [hdi]
      exact fun i hi ↦ g1.mine_map hE (fl res (by omega) _ (inRange_lt' hi)).1
    · rw [hsi]
      exact hw1 w0
    · rw [hsi, bf_off]
      exact hw1 w1
    · rw [hsi, bf_off]
      exact hw1 w2
    · rw [Array.length_toList, hn]
      omega
    · rw [Array.length_toList]
      omega
    · refine ⟨nw 896 (by decide), ?_⟩
      rw [ProverAsm.Bus.X64.LayoutTables.flatMap_one]
      exact hy1
    · rw [hdi, hsi]
      exact hreg
  -- The call.
  obtain ⟨kf, hkf⟩ := bus_placed hB.list (b := 18) (F := ProverX64V3Clmul.Bus.Closure7Closure0FromIter.code) rfl
  obtain ⟨-, -, -, -, -, -, hmal, -⟩ := hB.contracts.1
  have hrun := ProverAsm.Bus.X64.BalanceCallees.FoldHalves.fold_ends hkf hmal (S := c.S - 2464) (by omega) σ' t.toList y b (bf c.m0 896) _ hP
  have hst1 : st1 = ⟨st1.data, Kraken.label! foldHalvesLabel⟩ := by rw [← hl.2.2.1]
  rw [← hst1] at hrun
  have hr1 : Reaches s0 st1 := hr.trans hrl
  refine (eventually_reaches hrun).mono fun st2 ⟨hx2, hr2⟩ ↦ ?_
  rcases hx2 with ⟨hpc2, hsp2, ⟨σ'', p, hq1, hgift, ⟨hv1, hv2⟩, hcap, hnew, hdf⟩, hhole⟩ | hx2
  swap
  · exact .inr (refused_sub (leafJob_allocs hB.list) fold_callee hr1 hl.2.2.1 hr2 hx2)
  rw [hdi] at hq1 hv1 hcap
  have hN : t.toList.length / 2 = n := by rw [Array.length_toList, hn]; omega
  rw [hN] at hcap hnew
  obtain ⟨-, ⟨⟨hm1, hm2, hm3⟩, hlive2, hlive1⟩, hlv⟩ := hnew.resolve_left fun h ↦ by omega
  have hsp' : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [hsp2, hrsp1]
    generalize rspOf c.m0 = x
    bv_omega
  have hnb : ∀ q, InRange p (24 * n) q → σ'.own q ∨ (st1.data.dmem.get? q).isNone := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off hq
    rcases (hm3 i hi).1 with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  have fresh : (p, 24 * n) ∉ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X) := fun hx ↦ by
    have hq : InRange p (24 * n) p := by unfold InRange; rw [BitVec.sub_self]; exact Nat.mul_pos (by decide) hn0
    exact hk1.own_rt hx hq ((hnb p hq).elim .inl fun h ↦ .inr (.inl h))
  have hout : (foldHalves y t.toList.toArray).toList = (foldHalves y t).toList := rfl
  have hlen : (foldHalves y t).toList.length = n := by simp [foldHalves, hn]
  rw [hout] at hv1 hv2
  have hG : ∀ q, InRange (bf c.m0 res) 24 q → Mine c.S (balancePs c.m0) (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) c.m0 q := fun q hq ↦ (fl res (by omega) q hq).1
  have hb2 : Body c σ'' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ (X ++ [(p, 24 * n)]))) 0 st2.data := g1.rtCall (old := []) (new := [(p, 24 * n)]) hE (Sr := c.S - 2464) (by omega) hq1 hhole hsp' hdf
    (fun b ↦ by rw [hlv]; simp only [List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, or_false]; exact or_comm) (fun b hb ↦ by cases hb) hG
    (fun q hq ho ↦ by
      rcases hgift q ho with h | h
      · exact absurd h (Lent.now H hk1 (by omega) hL ⟨_, List.mem_cons_self, hq⟩).1
      · exact absurd h (not_none_of_some (g1.mine_map hE (hG q hq))))
    (fun q hq ↦ hq.elim) (fun b hb ↦ .inr fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hb
      exact (hnb q hq).imp_right .inl)
    (fun b hb ↦ by
      simp only [List.mem_append, List.mem_singleton] at hb ⊢
      rcases hb with hb | hb | hb | hb
      · exact .inl ⟨.inl hb, List.not_mem_nil⟩
      · exact .inl ⟨.inr (.inl hb), List.not_mem_nil⟩
      · exact .inl ⟨.inr (.inr hb), List.not_mem_nil⟩
      · exact .inr hb)
    (by
      have hn := own_nodup hk1
      have e : (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ (X ++ [(p, 24 * n)]))).Perm ((p, 24 * n) :: (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X))) := by
        simp only [← List.append_assoc]
        exact List.perm_append_singleton _ _
      exact e.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, hn⟩))
  have hst2 : Stay c [(res, res + 24)] (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) st1.data st2.data := by
    refine ⟨frSame_rt H hA hk1 (Sr := c.S - 2464) (by omega) hq1 fun o ho hq ↦ ⟨_, List.mem_singleton_self _, ?_⟩, ownSame_rt H hk1 (by decide) (Sr := c.S - 2464) (by omega) hq1 (fun b hb ↦ hb) fun b hb q hq hq' ↦ ?_⟩
    · have h1 := bf_range hE (by omega) (by omega) hq
      have h2 : (slot c.m0 2456 o).toNat = _ := bn o ho
      rw [h2] at h1
      show res ≤ o ∧ o < res + 24
      clear * - h1 hH hS2
      omega
    · rcases (hG q hq') with ⟨h1, -⟩ | h1 | h1
      · exact hk1.own_stk H hb hq (stk_ret H h1)
      · exact hk1.own_ps H hb hq h1
      · exact (hk1.own_stk H hb hq (stk_ret H (mine_frame hE (by omega) (by omega) hq').1))
  have hps2 : ∀ q, InRange (balancePs c.m0) 288 q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦ hq1.2.2.2.1 q fun hx ↦ by
    have back : RtMem σ' c.T lines st1.data.dmem q → False := fun hx ↦ (hk1.back hx).elim (H.ps_rt hq).2 (H.ps_blocks hq)
    rcases hx with hx | hx | hx | hx
    · exact back (.inl hx)
    · exact H.stk_blocks (stk_ret H (hk1.callee_ret (Sr := c.S - 2464) H (by decide) (by omega) (Nat.lt_of_lt_of_le hx (by omega)))) ⟨_, List.mem_cons_self, hq⟩
    · exact H.stk_blocks (stk_ret H (mine_frame hE (by omega) (by omega) hx).1) ⟨_, List.mem_cons_self, hq⟩
    · exact back (.inr (.inl hx))
  have hs2 : Sent c pv sp bytes σ'' st2.data := g2.keep (fun b _ hb ↦ by rw [hlv]; exact List.mem_cons_of_mem _ hb) hps2 (hst2.own.sub fun b hb ↦ List.mem_append_left _ hb)
  have hst : Stay c [(272, 296), (res, res + 24)] (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) st.data st2.data := ⟨(g3.fr.trans hst2.fr).mono (by
    simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
    intro r hr
    have hr : r = (0 - 8, 8 - 8) ∨ r = (280 - 8, 304 - 8) ∨ r = (res, res + 24) := by simpa [frOf] using hr
    rcases hr with rfl | rfl | rfl
    · exact .inl (by decide)
    · exact .inr ⟨(272, 296), List.mem_cons_self, by decide, by decide⟩
    · exact .inr ⟨(res, res + 24), List.mem_cons_of_mem _ (List.mem_singleton_self _), le_rfl, le_rfl⟩), g3.own.trans hst2.own⟩
  obtain ⟨cap, v1, v2, v3, -⟩ := hv1
  have hv2' : FW c st2.data (res + 8) p.toNat := by
    show WordAt _ (bf c.m0 (res + 8)) 8 _
    rw [← bf_off]
    exact wordAt_of_usizeAt v2
  have hv3' : FW c st2.data (res + 16) n := by
    show WordAt _ (bf c.m0 (res + 16)) 8 _
    rw [hlen] at v3
    rw [← bf_off]
    exact wordAt_of_usizeAt v3
  refine .inl ⟨hpc2.trans hl.2.2.2, p, σ'', h.keep hE hb2 hs2 (hst.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) (by rcases hres with rfl | rfl <;> decide), wordAt_of_usizeAt hcap, hv2', hv3', hv2,
    hst.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb), fun r hr _ ↦ (hq1.1.1 r hr).trans ?_⟩
  cases r <;> first
    | exact absurd hr (by decide)
    | exact tmpl_reg (st := st) hl k1
    | exact tmpl_reg (st := st) hl k2
    | exact tmpl_reg (st := st) hl k3
    | exact tmpl_reg (st := st) hl k4
    | exact (tmpl_reg (st := st) hl k5).trans h15.symm
    | exact (tmpl_reg (st := st) hl k6).trans hbx.symm

end

#guard_axioms fold_call

end

end ProverAsm.Bus.X64.Balance.CutState
