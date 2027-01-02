module

public import ProverX64V3Clmul.Whir.LigeroOpen.Return
public import ProverX64V3Clmul.Whir.LigeroOpen.Home
import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter
import ProverAsm.Model.Merkle.Complete.Groups
import ProverAsm.Bus.X64.Kit
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the start of the walk after the call of `rows`

`After`: what the call of `rows` leaves in the registers, in the frame and in the two blocks. `start27`: then the machine is `At27`, with the view `fx27` of the second part as a call of its own.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.Open (Has OpenArgs OpenPre openTables witnessBytes)
open ProverAsm.Statement (tableRegions TableDataAt)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Contract.Commit.Merkle (absorbTables)
open ProverAsm.Model.Merkle
open ProverAsm.Whir.Rec.Kit

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- The view of the call after `rows`. -/
def v27 (a : OpenArgs) (r rb : BitVec 64) (rc : Nat) (pb : BitVec 64) (pc : Nat) : Vw :=
  ⟨a, r, pb, pc, rb, rc, (⟨2 ^ a.N, cutOf a.N, fun j q ↦ treeNode a.N a.word j q⟩ : CutTree).groupPositions a.qs⟩

/-- What the second part reads of its caller's, besides three GOT slots: the witness, the queries, the tree's nodes and the tables of the hash functions. -/
def reads27 [Kraken.Labels] (a : OpenArgs) : List (BitVec 64 × Nat) :=
  [(a.w, witnessBytes), (a.q, 8 * a.qs.length), (a.b.nodes, 32 * (cutNodes a.N (cutOf a.N) a.word).length)] ++ tableRegions absorbTables

/-- The second part as a call of its own. -/
def fx27 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ2 : RtState) (a : OpenArgs) (m m2 : MachineData) (v : Vw) : Fx where
  rt := rt
  σ0 := σ2
  m0 := { m2 with regs := m.regs }
  S := S - 288
  F := 656
  Rd q := (∃ l ∈ ["malloc", "free", "memcpy"], InRange (gotAddr l) 8 q) ∨ InRegions (reads27 a) q
  Wr := InRange (reg m .rdi) 48
  gv := [(v.pb, 8 * v.pc), (v.rb, 8 * v.rc)]

/-- **After the return of `rows`**, at the state `d`; the frame starts at `b`, 656 bytes below the entry's RSP. -/
structure After [Host] (m : MachineData) (a : OpenArgs) (v : Vw) (d : MachineData) : Prop where
  rsp : reg d .rsp = rspOf m - BitVec.ofNat 64 656 + 8#64
  r15 : reg d .r15 = a.w
  r14 : reg d .r14 = reg m .rcx
  r13 : reg d .r13 = a.q
  rbp : reg d .rbp = v.pb
  words : ∀ w ∈ [(80, v.ps.length), (160, cutOf a.N), (264, v.rc), (272, v.rb.toNat), (280, 48 * v.ps.length), (288, v.pc), (296, v.pb.toNat), (328, (reg m .rdi).toNat)],
    WordAt d.dmem (rspOf m - BitVec.ofNat 64 656 + BitVec.ofNat 64 w.1) 8 w.2
  blk : Blk [v.pos, v.rows] d.dmem

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m : MachineData} {k : Nat} {σ2 : RtState} {lines2 : Nat → BitVec 64 × Nat}
  {m2 : MachineData} {rb pb : BitVec 64} {rc pc : Nat}

theorem tabs_pos : ∀ t ∈ absorbTables, 0 < t.2.length := by decide +kernel

theorem abs_open {t : Label × List UInt8} (ht : t ∈ absorbTables) : t ∈ openTables := by
  unfold openTables
  exact List.mem_append_right _ ht

/-- The bytes of a region that are parts of it. -/
theorem in_sub {X : BitVec 64 → Prop} {b : BitVec 64} {n o n' : Nat} (hw : NoWrap b n) (h : ∀ q, InRange b n q → X q) (ho : o + n' ≤ n) (h0 : 0 < n') : In X (b + BitVec.ofNat 64 o) n' :=
  ⟨Part.noWrap (c := (b, n)) ⟨o, rfl, ho, h0⟩ hw, h0, fun i hi ↦ h _ (by rw [shift_add]; exact inRange_lt (by omega))⟩

theorem sub_split (x : BitVec 64) (o n : Nat) : x - BitVec.ofNat 64 (o + n) + BitVec.ofNat 64 o = x - BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 o = y
  generalize BitVec.ofNat 64 n = z
  bv_omega

/-- The head of a list of three parts, as an equation that the kernel checks for any parts. -/
theorem append_cons4 {α : Type} (x a b c : α) (l t : List α) : [x, a, b, c] ++ l ++ t = x :: ([a, b, c] ++ l ++ t) := rfl

/-- **The regions that the second part reads** are among those that no code of the kit writes, and off the result. -/
theorem reads_sub (hO : OpenPre rt S σ T pool wp cell sc a m) : (reg m .rdi, 48) ∈ allRo a m ∧ ∀ r ∈ reads27 a, r ∈ allRo a m ∧ Apart r.1 r.2 (reg m .rdi) 48 := by
  have hrg : a.regions m = (reg m .rdi, 48) :: ([(a.w, witnessBytes), (a.q, 8 * a.qs.length), (8#64, 0)] ++ (CodewordBuf m.dmem a.w).toList ++
      [(a.b.ev, 8 * (nttEvals a.N).length), (a.b.tb, tableBytes * a.N), (a.b.nodes, 32 * (cutNodes a.N (cutOf a.N) a.word).length)]) := by
    unfold OpenArgs.regions
    exact append_cons4 _ _ _ _ _ _
  have mres : (reg m .rdi, 48) ∈ allRo a m := List.mem_append_left _ (List.mem_append_left _ (by rw [hrg]; exact List.mem_cons_self))
  have msub : ∀ r ∈ reads27 a, r ∈ allRo a m ∧ Apart r.1 r.2 (reg m .rdi) 48 := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · have ht : r ∈ ([(a.w, witnessBytes), (a.q, 8 * a.qs.length), (8#64, 0)] ++ (CodewordBuf m.dmem a.w).toList ++
          [(a.b.ev, 8 * (nttEvals a.N).length), (a.b.tb, tableBytes * a.N), (a.b.nodes, 32 * (cutNodes a.N (cutOf a.N) a.word).length)]) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      refine ⟨List.mem_append_left _ (List.mem_append_left _ (by rw [hrg]; exact List.mem_cons_of_mem _ ht)), ?_⟩
      have hp := hO.apart.1.2
      rw [hrg] at hp
      have := (List.pairwise_cons.mp hp).1 r ht
      unfold Apart at this ⊢
      simp only at this ⊢
      omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      have hm : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions openTables := List.mem_map.mpr ⟨t, abs_open ht, rfl⟩
      exact ⟨List.mem_append_left _ (List.mem_append_right _ hm), hO.apart.2.2 _ hm _ (by rw [hrg]; exact List.mem_cons_self)⟩
  exact ⟨mres, msub⟩

set_option maxHeartbeats 800000 in
/-- **The walk's start.** -/
theorem start27 (hO : OpenPre rt S σ T pool wp cell sc a m) (hqw : a.q.toNat + 8 * a.qs.length < 2 ^ 64) (hS : 944 ≤ S)
    (hk : CallKept rt (S - 288) σ T pool wp (sc.tbs 0) cell sc 656 [] (kP S m) m σ2 lines2 [(rb, 8 * rc), (pb, 8 * pc)] m2) {st : MachineState} (hd : st.data.dmem = m2.dmem) (hdf : st.data.df = false)
    (hpc : st.pc = Host.addrOf (k + 27)) (hA : After m a (v27 a (reg m .rdi) rb rc pb pc) st.data) : ∃ x v g, At27 rt S σ T pool wp cell sc a m k σ2 lines2 m2 x v g st := by
  have H := home hO (by omega)
  have R := roAt hO (by omega)
  obtain ⟨v, hv⟩ : ∃ v, v = v27 a (reg m .rdi) rb rc pb pc := ⟨_, rfl⟩
  rw [← hv] at hA
  obtain ⟨x, hx⟩ : ∃ x, x = fx27 rt S σ2 a m m2 v := ⟨_, rfl⟩
  have va : v.a = a := by rw [hv]; rfl
  have vr : v.r = reg m .rdi := by rw [hv]; rfl
  have vps : v.ps = v.tree.groupPositions v.a.qs := by rw [hv]; rfl
  have vb : v.rb = rb ∧ v.rc = rc ∧ v.pb = pb ∧ v.pc = pc := by rw [hv]; exact ⟨rfl, rfl, rfl, rfl⟩
  have e0 : x = ⟨rt, σ2, { m2 with regs := m.regs }, S - 288, 656, x.Rd, InRange (reg m .rdi) 48, [(v.pb, 8 * v.pc), (v.rb, 8 * v.rc)]⟩ := by rw [hx]; rfl
  have hRd : ∀ q, x.Rd q ↔ ((∃ l ∈ ["malloc", "free", "memcpy"], InRange (gotAddr l) 8 q) ∨ InRegions (reads27 a) q) := fun q ↦ by rw [hx]; rfl
  have e1 : x.rt = rt := by rw [hx]; rfl
  have e2 : x.σ0 = σ2 := by rw [hx]; rfl
  have e3 : x.m0 = { m2 with regs := m.regs } := by rw [hx]; rfl
  have e4 : x.S = S - 288 := by rw [hx]; rfl
  have e5 : x.Wr = InRange (reg m .rdi) 48 := by rw [hx]; rfl
  have e6 : x.gv = [(v.pb, 8 * v.pc), (v.rb, 8 * v.rc)] := by rw [hx]; rfl
  have eF : x.F = 656 := by rw [hx]; rfl
  clear hx
  -- The caller's regions.
  obtain ⟨mres, msub⟩ := reads_sub hO
  have now := fun {q : BitVec 64} (hq : InRegions (allRo a m) q) ↦ R.now H hk hq
  have roRt : ∀ q, InRegions (allRo a m) q → ¬ RtMem σ T sc.lines m.dmem q := by
    rintro q ⟨r, hr, hq⟩ (h | h | ⟨i, hi, h⟩)
    · exact (R.free q ⟨r, hr, hq⟩).1 h
    · exact not_none_of_some (mapped_in (R.map r hr) hq) h
    · obtain ⟨r', hr', hin⟩ := line_region hi h
      exact (R.free q ⟨r, hr, hq⟩).2.1 ⟨r', List.mem_append_left _ hr', hin⟩
  have hgot := hO.rt.2.2.2.2.1
  have gotRt : ∀ l ∈ runtimeSyms, ∀ q, InRange (gotAddr l) 8 q → ¬ RtMem σ T sc.lines m.dmem q := by
    intro l hl q hq hr
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (gotAddr l, 8)) hq
    obtain ⟨h1, -, h3⟩ := hgot.1 l hl
    rcases hr with h | h | ⟨j, hj, h⟩
    · exact h3 i hi h
    · exact not_none_of_some (h1.1 i hi) h
    · have hp0 : 0 < (sc.lines j).2 := Nat.pos_of_mul_pos_left (show 0 < (lineBlock (sc.lines j)).2 from Nat.lt_of_le_of_lt (Nat.zero_le _) h)
      exact hgot.2.1 _ ((hO.ready.1.2.2.2.1 j hj).2.1 hp0) l hl i hi h
  have base : ∀ q, HeapBase x.σ0 x.m0 x.gv q → RtMem σ T sc.lines m.dmem q := fun q h ↦ by
    rw [e2, e3, e6, vb.1, vb.2.1, vb.2.2.1, vb.2.2.2] at h
    have noB : ¬ InRegions [] q := fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
    rcases h with h | h | ⟨b, hb, hq⟩
    · exact (hk.back (.inl h)).resolve_right noB
    · exact (hk.back (.inr (.inl h))).resolve_right noB
    · exact (hk.own_src (b := b) (by simpa [or_comm] using hb) hq).resolve_right noB
  have hSt : ∀ q, x.St q → scratchRet m (S - 288) q ∨ InRange (reg m .rdi) 48 q := fun q hq ↦ by
    unfold Fx.St at hq
    rw [e3, e4, e5] at hq
    exact hq
  have resR : ∀ q, InRange (reg m .rdi) 48 q → InRegions (allRo a m) q := fun q hq ↦ ⟨_, mres, hq⟩
  have resN := (R.off _ mres).1.1
  have symG : ∀ l ∈ ["malloc", "free", "memcpy"], l ∈ runtimeSyms := by decide
  have hok : Ok x := by
    refine ⟨?_, by rw [eF, e4]; omega, by rw [e3]; exact hO.rule.1, by rw [eF], fun q hq ↦ ⟨fun hb ↦ ?_, fun l hl i hi e ↦ ?_⟩, fun q hq hs ↦ ?_, fun q hq ↦ ⟨fun hb ↦ ?_, fun hs ↦ ?_⟩⟩
    · rw [e3, e4]
      refine ⟨H.rt.1.1, H.rt.1.2.1, fun i hi ↦ ?_⟩
      have : scratchRet m (S - 288) (rspOf m - BitVec.ofNat 64 (S - 288) + BitVec.ofNat 64 i) := inRange_lt hi
      have h1 := hk.stk_map H this
      exact h1
    · exact (hSt q hq).elim (fun hs ↦ (H.stk_rt hs).2 (base q hb)) fun hr ↦ roRt q (resR q hr) (base q hb)
    · exact (hSt q hq).elim (fun hs ↦ H.rt.2.2.2.2.2 l hl i hi (e ▸ hs)) fun hr ↦ (R.off _ mres).2 l hl i hi (e ▸ hr)
    · rw [e5] at hq
      rw [e3, e4] at hs
      exact (now (resR q hq)).2.2.2.2.2 hs
    · rcases (hRd q).mp hq with ⟨l, hl, hq⟩ | ⟨r, hr, hq⟩
      · exact gotRt l (symG l hl) q hq (base q hb)
      · exact roRt q ⟨r, (msub r hr).1, hq⟩ (base q hb)
    · rcases (hRd q).mp hq with ⟨l, hl, hq⟩ | ⟨r, hr, hq⟩
      · obtain ⟨i, hi, rfl⟩ := exists_off (b := (gotAddr l, 8)) hq
        exact (hSt _ hs).elim (fun hs ↦ H.rt.2.2.2.2.2 l (symG l hl) i hi hs) fun hr ↦ (R.off _ mres).2 l (symG l hl) i hi hr
      · exact (hSt _ hs).elim (now ⟨r, (msub r hr).1, hq⟩).2.2.2.2.2 fun hr' ↦ not_both_of_apart (msub r hr).2 (R.off r (msub r hr).1).1.1 resN hq hr'
  -- What is read is as at the entry.
  have em : x.m0.dmem = m2.dmem := by rw [e3]
  have same : ∀ r ∈ reads27 a, ∀ i < r.2, m2.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ (now ⟨r, (msub r hr).1, inRange_lt hi⟩).1
  have mw : (a.w, witnessBytes) ∈ reads27 a := List.mem_cons_self
  have mq : (a.q, 8 * a.qs.length) ∈ reads27 a := List.mem_cons_of_mem _ List.mem_cons_self
  have mn : (a.b.nodes, 32 * (cutNodes a.N (cutOf a.N) a.word).length) ∈ reads27 a := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have rdS : ∀ r ∈ reads27 a, ∀ {o n : Nat}, o + n ≤ r.2 → 0 < n → In x.Rd (r.1 + BitVec.ofNat 64 o) n := fun r hr o n ho h0 ↦
    in_sub (R.off r (msub r hr).1).1.1 (fun q hq ↦ (hRd q).mpr (.inr ⟨r, hr, hq⟩)) ho h0
  have rdW : ∀ r ∈ reads27 a, 0 < r.2 → In x.Rd r.1 r.2 := fun r hr h0 ↦ by
    have := rdS r hr (o := 0) (n := r.2) (by omega) h0
    rwa [BitVec.add_zero] at this
  have ww : ∀ {o n : Nat}, o + 8 ≤ 176 → UsizeAt m.dmem (a.w + BitVec.ofNat 64 o) n → WordAt x.m0.dmem (a.w + BitVec.ofNat 64 o) 8 n := fun {o n} ho h ↦ by
    rw [em]
    refine (ProverAsm.Bus.X64.wordAt_of_usizeAt h).of_agree fun i hi ↦ ?_
    rw [shift_add]
    exact same _ mw (o + i) (by show o + i < 176; omega)
  have hnq : 0 < a.qs.length := List.length_pos_iff.mpr hO.some
  have hgR : ∀ l ∈ ["malloc", "free", "memcpy"], In x.Rd (gotAddr l) 8 := fun l hl ↦ ⟨(hgot.1 l (symG l hl)).2.1, by decide, fun i hi ↦ (hRd _).mpr (.inl ⟨l, hl, inRange_lt hi⟩)⟩
  have hsorted := CutTree.groupPositions_sorted v.tree v.a.qs
  rw [← vps] at hsorted
  have pget : ∀ {i : Nat} (hi : i < v.ps.length), v.p i = v.ps[i] := fun hi ↦ List.getD_eq_getElem _ _ hi
  have hv' : Ok' x v :=
    { ok := hok
      F := eF
      gv := e6
      gm := hgR _ (by decide)
      gf := hgR _ (by decide)
      gc := hgR _ (by decide)
      res := ⟨by rw [vr]; exact resN, by decide, fun i hi ↦ by rw [e5, vr]; exact inRange_lt hi⟩
      w := by rw [va]; exact rdW _ mw (by show 0 < 176; decide)
      q := fun t ht ↦ by
        have ht : t < v.a.qs.length := ht
        rw [va] at ht ⊢
        exact rdS _ mq (o := 8 * t) (by show 8 * t + 8 ≤ 8 * a.qs.length; omega) (by decide)
      qs := fun t ht ↦ by
        have ht : t < v.a.qs.length := ht
        unfold Vw.q
        rw [va] at ht ⊢
        rw [em, List.getD_eq_getElem _ _ ht]
        refine ((ProverAsm.Bus.X64.wordAt_of_usizeAt (hO.queries.2 t ht)).of_agree fun i hi ↦ ?_).2
        rw [show (off a.q (8 * t) : BitVec 64) = a.q + BitVec.ofNat 64 (8 * t) from rfl, shift_add]
        exact same _ mq _ (by show 8 * t + i < 8 * a.qs.length; omega)
      lanes := by rw [va]; exact ww (by decide) hO.witness.lanes
      qw := by show v.a.q.toNat + 8 * v.a.qs.length < 2 ^ 64; rw [va]; exact hqw
      qgot := by show ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange v.a.q (8 * v.a.qs.length) (gotAddr l + BitVec.ofNat 64 i); rw [va]; exact (R.off _ (msub _ mq).1).2
      nq0 := by show 0 < v.a.qs.length; rw [va]; exact hnq
      few := by show v.a.qs.length * 2 ^ cutOf v.a.N < 2 ^ 38; rw [va]; exact hO.few
      mono := fun i j hij hj ↦ by
        rw [pget hj, pget (Nat.lt_trans hij hj)]
        exact List.pairwise_iff_getElem.mp hsorted i j (Nat.lt_trans hij hj) hj hij
      find := fun t ht ↦ by
        have ht : t < v.a.qs.length := ht
        have hm : v.a.qs[t] ∈ v.ps := by rw [vps]; exact (CutTree.mem_groupPositions _ _ _).mpr ⟨_, List.getElem_mem ht, rfl⟩
        obtain ⟨s, hs, he⟩ := List.getElem_of_mem hm
        exact ⟨s, hs, by rw [pget hs, he]; exact (List.getD_eq_getElem _ _ ht).symm⟩ }
  have hN : a.N ≤ 56 := by
    refine Nat.le_of_not_lt fun h ↦ ?_
    have h1 : 2 ^ 57 ≤ 2 ^ a.N := Nat.pow_le_pow_right (by decide) h
    have h2 := hO.fits
    have h3 : Open.rowWords = 48 := rfl
    rw [h3] at h2
    omega
  obtain ⟨⟨_, -, t8, t16, -⟩, tdig, -, tsz⟩ := hO.witness.tree
  have sh : ∀ {o o' : Nat}, (off (off a.w o) o' : BitVec 64) = a.w + BitVec.ofNat 64 (o + o') := fun {o o'} ↦ shift_add _ _ _
  rw [sh] at t8 t16 tsz
  have hT : Tr x v :=
    { ps := vps
      rows := by rw [va]; exact hO.rows
      len := by rw [va]; exact fun q hq ↦ by rw [hO.leaf q hq, List.length_map, List.length_range]
      size := by rw [va]; exact ww (by decide) tsz
      ptr := by rw [va]; exact ww (by decide) t8
      cnt := by rw [va]; exact ww (by decide) t16
      nodes := by rw [va]; exact rdW _ mn (Nat.mul_pos (by decide) (nodes_pos _ _))
      digests := by
        rw [va, em]
        refine ⟨tdig.1, fun i hi ↦ (same _ mn i ?_).trans (tdig.2 i hi)⟩
        rwa [ProverAsm.Commit.X64.Finish.length_flatMap_digest] at hi
      dim := by rw [va]; exact ⟨hO.dim, hN⟩ }
  have hTb : Tabs x :=
    { rd := fun t ht ↦ rdW ((Kraken.label! t.1).toBitVec, t.2.length) (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) (tabs_pos t ht)
      dat := fun t ht ↦ by
        obtain ⟨⟨h1, h2⟩, -⟩ := hO.tables t (abs_open ht)
        refine ⟨fun i hi ↦ ?_, h2⟩
        rw [em]
        exact (same ((Kraken.label! t.1).toBitVec, t.2.length) (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) i hi).trans (h1 i hi) }
  -- The heap.
  obtain ⟨freed, hfr, hD, -⟩ := id hk.run
  have hgv : x.gv = blks [v.pos, v.rows] := e6
  have hp : Hp x (blks [v.pos, v.rows]) st.data := by
    have hl : ∀ b ∈ x.gv, b ∈ x.σ0.live := by
      rw [e6, e2, vb.1, vb.2.1, vb.2.2.1, vb.2.2.2]
      exact fun b hb ↦ hk.own.live b (by simpa [or_comm] using hb)
    obtain ⟨⟨σ', hh⟩, -⟩ := Hp.start (x := x) (by rw [e1, e2, em]; exact hD.1) hl (by rw [e3]; exact hk.df)
    rw [hgv] at hh
    exact ⟨⟨σ', by rw [hgv]; exact hh.congr (by rw [← hgv]; exact hok.st) (hd.trans em.symm)⟩, hdf⟩
  -- The ghosts.
  obtain ⟨G, hG⟩ : ∃ G : Nat → BitVec 64, G = fun j ↦ if j = 18 then gotAddr "malloc" else if j = 19 then gotAddr "free" else if j = 20 then gotAddr "memcpy" else if j = 22 then v.pb else if j = 23 then BitVec.ofNat 64 v.pc else
    if j = 24 then BitVec.ofNat 64 v.ps.length else if j = 25 then v.rb else if j = 26 then BitVec.ofNat 64 v.rc else if j = 27 then BitVec.ofNat 64 (48 * v.ps.length) else BitVec.ofNat 64 (cutOf a.N) := ⟨_, rfl⟩
  have hf := g0_fixed x G
  obtain ⟨g, hg⟩ : ∃ g, g = g0 x G := ⟨_, rfl⟩
  rw [← hg] at hf
  have gr : ∀ r : Reg64, g r.idx = reg m r := fun r ↦ (hf.regs r).trans (by rw [e3])
  have f : Gh v g :=
    { g2 := by
        refine (gr .rcx).trans ?_
        show _ = BitVec.ofNat 64 v.a.qs.length
        rw [va, ← hO.rcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      g3 := by rw [va]; exact (gr .rdx).trans hO.rdx
      g4 := by rw [va]; exact (gr .rsi).trans hO.rsi
      g5 := by rw [vr]; exact gr .rdi
      g18 := by rw [hg, hG]; rfl
      g19 := by rw [hg, hG]; rfl
      g20 := by rw [hg, hG]; rfl
      g22 := by rw [hg, hG]; rfl
      g23 := by rw [hg, hG]; rfl
      g24 := by rw [hg, hG]; rfl
      g25 := by rw [hg, hG]; rfl
      g26 := by rw [hg, hG]; rfl
      g27 := by rw [hg, hG]; rfl
      g28 := by rw [va, hg, hG]; rfl }
  have hF : F27 v g st.data := { f with blk := hA.blk }
  obtain ⟨hR, hal⟩ := F27.good (k := k) hv' g st.data hF hp
  have g17 : g 17 = rspOf m - BitVec.ofNat 64 656 := by rw [base_eq hf, e3, eF]; rfl
  have hb0 : (c27.envAt k g st.data).regions[0]? = some (g 17, 664) := rfl
  have b0 : (c27.envAt k g st.data).base 0 = rspOf m - BitVec.ofNat 64 656 := (Env.base_eq hb0).trans g17
  have sz := (hp.size (mem_blks (o := v.rows) (by simp))).2.1
  have sz' := (hp.size (mem_blks (o := v.pos) (by simp))).2.1
  have sz : 8 * v.rc < 2 ^ 63 := sz
  have sz' : 8 * v.pc < 2 ^ 63 := sz'
  have sl : 8 * (48 * v.ps.length) ≤ 8 * v.rc := (hA.blk.all v.rows (by simp)).1
  have tn : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  have hc : cutOf a.N < 64 := by unfold cutOf; split <;> decide
  -- A word of the frame.
  have wd : ∀ {o n : Nat} {s : Sym}, WordAt st.data.dmem (rspOf m - BitVec.ofNat 64 656 + BitVec.ofNat 64 o) 8 n → (s.eval (c27.envAt k g st.data)).toNat = n →
      ∀ i < 8, st.data.dmem.get? ((c27.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + i)) = some (NativeRustcX64.Sym.byteOf (s.eval (c27.envAt k g st.data)) i) := fun {o n s} h hs i hi ↦ by
    rw [b0, ← shift_add]
    exact ChunkWalk.byte_of_word h hs hi
  have wsv : ∀ (r : Reg64) (o n : Nat), (r, rspOf m - BitVec.ofNat 64 n) ∈ ProverAsm.Contract.Whir.pushed m → o + n = 656 → ∀ i < 8, st.data.dmem.get? ((c27.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + i)) =
      some (NativeRustcX64.Sym.byteOf ((Sym.var r.idx).eval (c27.envAt k g st.data)) i) := fun r o n hr ho ↦ wd (n := (reg m r).toNat) (by
    rw [hd, show rspOf m - BitVec.ofNat 64 656 + BitVec.ofNat 64 o = rspOf m - BitVec.ofNat 64 n by rw [← ho]; exact sub_split _ _ _]
    exact hk.saved _ hr) (congrArg BitVec.toNat (gr r))
  have wgt : ∀ (l : Label) (r n : Nat), l ∈ runtimeSyms → (c27.regions g)[r]? = some (gotAddr l, n) → ∀ i < 8, st.data.dmem.get? ((c27.envAt k g st.data).base r + BitVec.ofNat 64 (0 + i)) =
      some (NativeRustcX64.Sym.byteOf ((Sym.label l).eval (c27.envAt k g st.data)) i) := fun l r n hl hb i hi ↦ by
    rw [show (c27.envAt k g st.data).base r = gotAddr l from Env.base_eq hb, Nat.zero_add, hd]
    exact ChunkWalk.byte_of_word (hD.1.2.2.1 l hl).1 rfl hi
  have W := hA.words
  simp only [List.forall_mem_cons] at W
  obtain ⟨W80, W160, W264, W272, W280, W288, W296, W328, -⟩ := W
  refine ⟨x, v, g, ⟨H, by rw [vb.1, vb.2.1, vb.2.2.1, vb.2.2.2]; exact hk, ⟨va, vr⟩, e0, hv', hT, hTb, .start hok hf hp hR hpc rfl (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ ?_) hal (by rw [hd, em]; exact SameOutside.refl _ _) hF⟩⟩
  · have hp' : p ∈ [(Reg64.rsp, Sym.ptr 0 8), (.r15, .var 4), (.r14, .var 2), (.r13, .var 3), (.rbp, .var 22)] := hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact hA.rsp.trans (by rw [← g17]; exact (eval_ptr hb0 8).symm)
    · exact hA.r15.trans (by rw [← va]; exact f.g4.symm)
    · exact hA.r14.trans (gr .rcx).symm
    · exact hA.r13.trans (by rw [← va]; exact f.g3.symm)
    · exact hA.rbp.trans f.g22.symm
  · have hw : w ∈ [(⟨4, 168, 8, .lit 16⟩ : Write), ⟨0, 160, 8, .var 28⟩, ⟨0, 80, 8, .var 24⟩, ⟨0, 264, 8, .var 26⟩, ⟨0, 272, 8, .var 25⟩, ⟨0, 280, 8, .var 27⟩, ⟨0, 288, 8, .var 23⟩, ⟨0, 296, 8, .var 22⟩, ⟨0, 656, 8, .var 16⟩,
        ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩, ⟨3, 0, 8, .label "memcpy"⟩, ⟨0, 648, 8, .var 7⟩, ⟨0, 640, 8, .var 15⟩, ⟨0, 632, 8, .var 14⟩, ⟨0, 624, 8, .var 13⟩, ⟨0, 616, 8, .var 12⟩, ⟨0, 608, 8, .var 1⟩, ⟨0, 328, 8, .var 5⟩] := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro i hi
      rw [show (c27.envAt k g st.data).base 4 = g 4 from Env.base_eq (show (c27.regions g)[4]? = some (g 4, 176) from rfl), f.g4, ← shift_add, hd, ← em]
      exact ChunkWalk.byte_of_word hv'.lanes rfl hi
    · exact wd (o := 160) (s := .var 28) W160 ((congrArg BitVec.toNat f.g28).trans (by rw [va]; exact tn (by omega)))
    · exact wd (o := 80) (s := .var 24) W80 ((congrArg BitVec.toNat f.g24).trans (tn (by omega)))
    · exact wd (o := 264) (s := .var 26) W264 ((congrArg BitVec.toNat f.g26).trans (tn (by omega)))
    · exact wd (o := 272) (s := .var 25) W272 (congrArg BitVec.toNat f.g25)
    · exact wd (o := 280) (s := .var 27) W280 ((congrArg BitVec.toNat f.g27).trans (tn (by omega)))
    · exact wd (o := 288) (s := .var 23) W288 ((congrArg BitVec.toNat f.g23).trans (tn (by omega)))
    · exact wd (o := 296) (s := .var 22) W296 (congrArg BitVec.toNat f.g22)
    · intro i hi
      show st.data.dmem.get? ((c27.envAt k g st.data).base 0 + BitVec.ofNat 64 (656 + i)) = some (NativeRustcX64.Sym.byteOf (g 16) i)
      rw [Env.base_eq hb0, ← shift_add, ← eF, hf.base, hf.ret, hd, ← em]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := hok.stk.2.2 (x.S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · exact wgt "malloc" 1 8 (by decide) (by rw [← f.g18]; rfl)
    · exact wgt "free" 2 8 (by decide) (by rw [← f.g19]; rfl)
    · exact wgt "memcpy" 3 8 (by decide) (by rw [← f.g20]; rfl)
    · exact wsv .rbp 648 8 (List.mem_of_getElem? (i := 5) rfl) rfl
    · exact wsv .r15 640 16 (List.mem_of_getElem? (i := 4) rfl) rfl
    · exact wsv .r14 632 24 (List.mem_of_getElem? (i := 3) rfl) rfl
    · exact wsv .r13 624 32 (List.mem_of_getElem? (i := 2) rfl) rfl
    · exact wsv .r12 616 40 (List.mem_of_getElem? (i := 1) rfl) rfl
    · exact wsv .rbx 608 48 (List.mem_of_getElem? (i := 0) rfl) rfl
    · exact wd (o := 328) (s := .var 5) W328 (by rw [← vr]; exact congrArg BitVec.toNat f.g5)
  · have hp' : p ∈ L.labs := hp'
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact f.g18
    · exact f.g19
    · exact f.g20

end

end

#guard_axioms start27

end ProverX64V3Clmul.Whir.LigeroOpen
