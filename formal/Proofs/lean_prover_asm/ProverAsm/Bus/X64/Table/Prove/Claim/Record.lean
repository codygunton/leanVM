module

public import ProverAsm.Bus.X64.Table.Prove.ClaimKeep
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Claim.Walks
import all ProverAsm.Bus.X64.Table.Prove.Claim.Walks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The record of a table's claim is written (5410 to 5090 or 5523)

`record`: from a state with the point copied to its buffer, the code writes the claim's two `Vec`s in the buffer of the claims, and goes to the next table or to the end.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Claim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option Elab.async false

/-- **After the claim of table `i`**: at the next table, or with all six claims. -/
@[expose] public def Next [Host] (c : TCall) (k i : Nat) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (st : MachineState) : Prop :=
  At k 5090 (fun m ↦ ∃ σ'' cb, ClaimCut c (i + 1) σ'' lines P d res cb sp bytes pv m) st ∨ At k 5523 (fun m ↦ ∃ σ'' cb, DoneCut c σ'' lines P d res cb sp bytes pv m) st

/-- The leaves of the record's walk, without the registers of the next cut. -/
def RecOk (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 (8 : Nat))) && decide (S.reg .rbp = some (.var 18)) && writesWithin S [(1, 0, 48)] && hasWord recT S 1 0 (.var 25) && hasWord recT S 1 8 (.var 24) && hasWord recT S 1 16 (.var 25) &&
    hasWord recT S 1 24 (.var 26) && hasWord recT S 1 32 (.var 27) && hasWord recT S 1 40 (.var 28)

theorem recOk0 : RecOk wRec.S0 = true := by decide +kernel
theorem recOk1 : RecOk wRec.S1 = true := by decide +kernel

/-- The place of record `i`, as the code computes it. -/
theorem rec_off (res : BitVec 64) {i : Nat} (hi : i < 6) :
    BinOp.add.apply .W64 res (BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 i) (BinOp.mul.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) =
      off res (claimsBytes * i) + BitVec.ofInt 64 0 := by
  rw [add64, shl64 _ (by decide), add64, mul64, add_ofInt_zero]
  exact congrArg (res + ·) ((by decide : ∀ i < 6, (BitVec.ofNat 64 i + BitVec.ofNat 64 i * BitVec.ofNat 64 2) <<< 4 = BitVec.ofNat 64 (claimsBytes * i)) i hi)

/-- **The record of a claim.** -/
public theorem record [Host] {c : TCall} {k i : Nat} {σ' σ4 : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res p : BitVec 64} {cb : List ClaimBufs} {ev : BitVec 64 × Nat} {sp : Sponge}
    {bytes : List UInt8} {pv : VecHdr} {m : MachineData} {s0 st : MachineState} {F : MachineState → Prop} {own : List (BitVec 64 × Nat)} (he : Entry c) (H : HomeC c) (hp : Placed tableCode k)
    (h : SentCut c i σ' lines P d res cb ev sp bytes pv m) (hpc : st.pc = Host.addrOf (k + 5410)) (hk : KeptC c (depth c.m0) σ4 lines own st.data)
    (s : Stay c [] (P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1) m st.data)
    (hown : (P.blocks c.a.n ++ claimBlocks res (cb ++ [((p, (d.tables.getD i default).tau), ev)]) ++ pv.block 1).Perm own) (hp0 : p ≠ 0) (hp8 : p.toNat % 8 = 0)
    (hes : Statement.Bus.EsAt st.data.dmem p (d.chi.take (d.tables.getD i default).tau)) (h13 : reg st.data .r13 = BitVec.ofNat 64 i) (h15 : reg st.data .r15 = P.tables)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 c.a.n) (h14 : reg st.data .r14 = p) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ Next c k i lines P d res sp bytes pv st ∨ F st) st := by
  obtain ⟨_, _, hdr⟩ := sentAt_driver h.run
  obtain ⟨h6, hl⟩ := he.sizes le_rfl hdr
  have hn := he.small
  have htau := he.tau_le h.lt hdr
  generalize hT : (d.tables.getD i default).tau = tau at *
  have hF := h.finals
  have hi6 := h.lt
  have c48 : claimsBytes = 48 := rfl
  have c48i : ∀ j, claimsBytes * j = 48 * j := fun _ ↦ rfl
  have c48' := c48i i
  -- The blocks: the buffer of the claims, and the others.
  let tl : List (BitVec 64 × Nat) := (((cb ++ [((p, tau), ev)]).flatMap fun b : ClaimBufs ↦ [(b.1.1, 24 * b.1.2), (b.2.1, 24 * b.2.2)]).filter fun r ↦ 0 < r.2)
  let bs : List (BitVec 64 × Nat) := P.blocks c.a.n ++ tl ++ pv.block 1
  have k5 := hk.perm hown
  have hmid : (P.blocks c.a.n ++ claimBlocks res (cb ++ [((p, tau), ev)]) ++ pv.block 1).Perm ((res, 6 * claimsBytes) :: bs) := by
    show (P.blocks c.a.n ++ ((res, 6 * claimsBytes) :: tl) ++ pv.block 1).Perm _
    rw [List.append_assoc, List.cons_append]
    refine List.perm_middle.trans (.cons _ ?_)
    rw [← List.append_assoc]
  have hnr : (res, 6 * claimsBytes) ∉ bs := (List.nodup_cons.mp (hmid.nodup_iff.mp (own_nodup k5))).1
  have hres := hmid.mem_iff.mpr (List.mem_cons_self (a := (res, 6 * claimsBytes)) (l := bs))
  have hbs : ∀ b ∈ bs, b ∈ P.blocks c.a.n ++ claimBlocks res (cb ++ [((p, tau), ev)]) ++ pv.block 1 := fun b hb ↦ hmid.mem_iff.mpr (.tail _ hb)
  obtain ⟨-, hrw, -, -, -, -⟩ := own_live k5 hres
  have hevb : (ev.1, 24 * ev.2) ∈ P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨-, -, hev0, hevs, hevp, -⟩ := own_live (hF.body.keptC H) hevb
  simp only at hev0 hevs hevp
  have words := h.words.stay s
  have evw := fun {o v : Nat} (ho : o ∈ [96, 160, 256, 576]) (hw : FW c m o v) ↦ s.word (os := [96, 160, 256, 576]) (by decide) ho hw
  let len := (evalsAt d i).length
  have hlen : len < 2 ^ 64 := by have := h.evals.len.2; show (evalsAt d i).length < _; omega
  let vs : List (BitVec 64) := [off res (claimsBytes * i), res, BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n, p, BitVec.ofNat 64 tau, BitVec.ofNat 64 ev.2, ev.1, BitVec.ofNat 64 len]
  let env := recT.envAt k (gh c vs) st.data
  have hrs : recT.regions (gh c vs) = frameReg c.m0 :: [(off res (claimsBytes * i), 48)] := rfl
  have hsn : ∀ r ∈ [(off res (claimsBytes * i), 48)], Seen c.S c.m0 st.data.dmem r := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact (own_seen H k5 hres).part (o := claimsBytes * i) (k := 48) (by simp only; omega) (by decide)
  have hregs : AllOf (fun q : Reg64 × Sym ↦ reg st.data q.1 = q.2.eval env) recT.regs :=
    ⟨(k5.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, s.rbp.trans hF.body.rbp, h13, h15, hbx, h14, trivial⟩
  have hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem (env.base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval env)) recT.words :=
    ⟨frame_in H hrs (.of words.res rfl), frame_in H hrs (.ofNat (evw (by decide) (hT ▸ h.evals.tau))), frame_in H hrs (.ofNat (evw (by decide) h.evals.buf.2)), frame_in H hrs (.of (evw (by decide) h.evals.buf.1) rfl),
      frame_in H hrs (.ofNat (evw (by decide) h.evals.len.1)), frame_in H hrs (.ofNat words.six), trivial⟩
  have hsep : SepRo recT.ro 1 [(off res (claimsBytes * i), 48)] := ⟨trivial, trivial⟩
  -- What both leaves have.
  have key : ∀ (lf : Leaf) (st5 : MachineState), lf.Holds env k st5 → RecOk lf.S = true →
      Finals c σ4 lines P d (claimBlocks res (cb ++ [((p, tau), ev)])) sp bytes pv st5.data ∧ WordsC c res st5.data ∧ ClaimsTo st5.data.dmem res d (cb ++ [((p, tau), ev)]) := by
    intro lf st5 hl5 hok
    simp only [RecOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, w0⟩, w8⟩, w16⟩, w24⟩, w32⟩, w40⟩ := hok
    obtain ⟨k6, f6, q6⟩ := tmpl_leaf (f' := depth c.m0) H k5 hrs hsn hsep hl5 o1 (by omega) o3 (fun q hq ↦ by
      rw [List.mem_singleton.mp hq]
      refine .inr ⟨by decide, fun b n hb ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (off res (claimsBytes * i), 48) = some (b, n) from hb))
      refine ⟨le_rfl, fun q hq ↦ .inr ⟨_, hres, ?_⟩⟩
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by simp only; omega))
    have hbase : (off res (claimsBytes * i)).toNat = res.toNat + claimsBytes * i := toNat_add_ofNat _ _ (by unfold NoWrap at hrw; simp only at hrw; omega)
    have same : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ (res.toNat + claimsBytes * i ≤ q.toNat ∧ q.toNat < res.toNat + claimsBytes * i + 48) → st5.data.dmem.get? q = st.data.dmem.get? q := fun q hq hx ↦
      q6 q hq fun r hr _ b n hb ↦ by
        rw [List.mem_singleton.mp hr] at hb ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (off res (claimsBytes * i), 48) = some (b, n) from hb))
        rw [hbase]
        exact hx
    have offres : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ InRange res (6 * claimsBytes) q := fun b hb q hq hx ↦ hnr (own_eq k5 (hbs b hb) hres hq hx ▸ hb)
    have inr : ∀ q, res.toNat + claimsBytes * i ≤ q.toNat ∧ q.toNat < res.toNat + claimsBytes * i + 48 → InRange res (6 * claimsBytes) q := fun q hq ↦ (inRange_iff hrw).mpr (by simp only; omega)
    have sblk : OwnSame bs st.data.dmem st5.data.dmem := fun b hb q hq ↦ same q (k5.own_stk H (hbs b hb) hq) fun hx ↦ offres b hb q hq (inr q hx)
    have s5 : Stay c [] bs st.data st5.data := by
      refine ⟨(tmpl_reg hl5 o2).trans (s.rbp.trans hF.body.rbp).symm, f6, sblk, fun q hq ↦ same q (fun hx ↦ H.stk_blocks hx (inl_reg hq)) fun hx ↦ k5.own_rw H hres (inr q hx) hq⟩
    -- From the cut to here.
    have keep : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1 ∧ b ∈ bs := fun b hb ↦ (List.mem_append.mp hb).elim
      (fun hb ↦ ⟨List.mem_append_left _ (List.mem_append_left _ hb), List.mem_append_left _ (List.mem_append_left _ hb)⟩) fun hb ↦ ⟨List.mem_append_right _ hb, List.mem_append_right _ hb⟩
    have sA := (s.sub (bs' := P.blocks c.a.n ++ pv.block 1) fun b hb ↦ (keep b hb).1).trans (s5.sub (bs' := P.blocks c.a.n ++ pv.block 1) fun b hb ↦ (keep b hb).2) fun _ hb ↦ hb
    have hB := hF.body.stay he H sA k6 fun _ hb ↦ List.mem_append_right _ hb
    refine ⟨hF.stay hB sA h6.le hl.le fun _ hb ↦ List.mem_append_left _ hb, words.stay s5, ?_⟩
    -- The record.
    have hreg1 : (recT.regions (gh c vs))[1]? = some (off res (claimsBytes * i), 48) := rfl
    have rw1 := fun {o v} (hx : hasWord recT lf.S 1 o v = true) ↦ leaf_word hl5.1 hx hreg1
    have v25 : ((Sym.var 25).eval env).toNat = tau := ofNat_word (n := tau) (by omega)
    have v26 : ((Sym.var 26).eval env).toNat = ev.2 := ofNat_word (n := ev.2) (by omega)
    have v28 : ((Sym.var 28).eval env).toNat = len := ofNat_word hlen
    have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
    have u0 : WordAt st5.data.dmem (off res (claimsBytes * i) + BitVec.ofNat 64 0) 8 ((Sym.var 25).eval env).toNat := rw1 w0; have u8 : WordAt st5.data.dmem (off res (claimsBytes * i) + BitVec.ofNat 64 8) 8 ((Sym.var 24).eval env).toNat := rw1 w8; have u16 : WordAt st5.data.dmem (off res (claimsBytes * i) + BitVec.ofNat 64 16) 8 ((Sym.var 25).eval env).toNat := rw1 w16; have u24 : WordAt st5.data.dmem (off res (claimsBytes * i) + BitVec.ofNat 64 24) 8 ((Sym.var 26).eval env).toNat := rw1 w24; have u32 : WordAt st5.data.dmem (off res (claimsBytes * i) + BitVec.ofNat 64 32) 8 ((Sym.var 27).eval env).toNat := rw1 w32; have u40 : WordAt st5.data.dmem (off res (claimsBytes * i) + BitVec.ofNat 64 40) 8 ((Sym.var 28).eval env).toNat := rw1 w40
    rw [v25, z0] at u0
    rw [v25] at u16
    rw [v26] at u24
    rw [v28] at u40
    have b1 : BufAt st5.data.dmem (off res (claimsBytes * i)) (p, tau) tau :=
      ⟨⟨tau, ProverAsm.Bus.X64.usizeAt_of_wordAt u0 (by omega), ProverAsm.Bus.X64.usizeAt_of_wordAt u8 p.isLt, ProverAsm.Bus.X64.usizeAt_of_wordAt u16 (by omega), le_rfl, by omega, hp0, hp8⟩,
        ProverAsm.Bus.X64.usizeAt_of_wordAt u0 (by omega)⟩
    have e24 : off res (claimsBytes * i + 24) = off (off res (claimsBytes * i)) 24 := (off_off _ _ _).symm
    have b2 : BufAt st5.data.dmem (off res (claimsBytes * i + 24)) ev len := by
      rw [e24]
      refine ⟨⟨ev.2, ProverAsm.Bus.X64.usizeAt_of_wordAt u24 (by omega), ?_, ?_, h.evals.len.2, by omega, hev0, h.evals.align⟩, ProverAsm.Bus.X64.usizeAt_of_wordAt u24 (by omega)⟩
      · rw [off_off]; exact ProverAsm.Bus.X64.usizeAt_of_wordAt u32 ev.1.isLt
      · rw [off_off]; exact ProverAsm.Bus.X64.usizeAt_of_wordAt u40 hlen
    have inTl : ∀ b ∈ [(p, 24 * tau), (ev.1, 24 * ev.2)], 0 < b.2 → b ∈ bs := fun b hb h0 ↦ by
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨((p, tau), ev), List.mem_append_right _ (List.mem_singleton_self _), hb⟩, by simpa using h0⟩))
    have cbo : ∀ b ∈ (cb.flatMap fun b : ClaimBufs ↦ [(b.1.1, 24 * b.1.2), (b.2.1, 24 * b.2.2)]).filter (fun r ↦ 0 < r.2), b ∈ P.blocks c.a.n ++ evalBlocks res cb ev ++ pv.block 1 ∧ b ∈ bs := fun b hb ↦ by
      refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (.tail _ hb))), List.mem_append_left _ (List.mem_append_right _ ?_)⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
      refine List.mem_filter.mpr ⟨?_, h2⟩
      rw [List.flatMap_append]
      exact List.mem_append_left _ h1
    have cl4 : ClaimsTo st.data.dmem res d cb := claims_keep h.claims (fun j hj i' hi' ↦ by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact s.blocks _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (.head _)))) _ (inRange_lt' (by have := h.count; have := c48i j; simp only; omega)))
      fun b hb ↦ s.blocks.same (cbo b hb).1 le_rfl
    have cl5 : ClaimsTo st5.data.dmem res d cb := claims_keep cl4 (fun j hj i' hi' ↦ by
        have hc := h.count
        have cj := c48i j
        have hlt : claimsBytes * j + i' < 6 * claimsBytes := by omega
        have hn' : (res + BitVec.ofNat 64 (claimsBytes * j + i')).toNat = res.toNat + (claimsBytes * j + i') := toNat_add_ofNat _ _ (by unfold NoWrap at hrw; simp only at hrw; omega)
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact same _ (k5.own_stk H hres (inRange_lt' hlt)) (by rw [hn']; omega))
      fun b hb ↦ s5.blocks.same (cbo b hb).2 le_rfl
    have hc := h.count
    subst hc
    refine claims_snoc cl5 ?_ ?_ b2 ?_
    · rw [hT, hl, Nat.min_eq_left htau]
      exact b1
    · rw [hT]
      refine es_keep hes ?_
      rw [List.length_take, hl, Nat.min_eq_left htau]
      by_cases h0 : tau = 0
      · intro j hj; omega
      · exact s5.blocks.same (inTl (p, 24 * tau) (.head _) (by simp only; omega)) le_rfl
    · refine es_keep (es_keep h.evals.vals (s.blocks.same hevb ?_)) (s5.blocks.same (inTl (ev.1, 24 * ev.2) (.tail _ (.head _)) hevp) ?_)
      all_goals exact Nat.mul_le_mul_left _ h.evals.len.2
  have cmp : ∀ i < 6, decide (BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 6) = decide (i + 1 = 6) := by decide
  have hcount : (cb ++ [((p, tau), ev)]).length = i + 1 := by rw [List.length_append, h.count]; rfl
  refine tmpl_walk H k5 hp wRec hrs hsn hsep hpc (fun _ hm ↦ mem_of_allOf hregs hm) (fun _ hm ↦ mem_of_allOf hwords hm) (fun _ h ↦ by cases h) (fun q hq ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st5 hl5 _ ↦ .done _ (.inl (.inl ⟨hl5.2.2, σ4, cb ++ [((p, tau), ev)], ?_⟩)), fun st5 hl5 _ ↦ .done _ (.inl (.inr ⟨hl5.2.2, σ4, cb ++ [((p, tau), ev)], ?_⟩)), trivial⟩
  · rw [List.mem_singleton.mp hq]
    exact rec_off res h.lt
  · obtain ⟨a1, a2, a3⟩ := key _ _ hl5 recOk0
    have hx := hl5.2.1.1
    change (!CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) = true at hx
    rw [add64, eq64, cmp i hi6] at hx
    have hne : i + 1 ≠ 6 := by simpa using hx
    refine ⟨by omega, hcount, h.run, a1, a2, ?_, tmpl_reg hl5 (show wRec.S0.reg .r15 = some (.var 22) by decide +kernel), tmpl_reg hl5 (show wRec.S0.reg .rbx = some (.var 23) by decide +kernel), a3⟩
    refine (tmpl_reg hl5 (show wRec.S0.reg .r13 = some (.bin .add .W64 (.var 21) (.lit 1)) by decide +kernel)).trans ?_
    exact (add64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1)).trans (BitVec.ofNat_add _ _).symm
  · obtain ⟨a1, a2, a3⟩ := key _ _ hl5 recOk1
    have hx := hl5.2.1.1
    change (!CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) = false at hx
    rw [add64, eq64, cmp i hi6] at hx
    have he6 : i + 1 = 6 := by simpa using hx
    exact ⟨hcount.trans he6, he6 ▸ h.run, a1, tmpl_reg hl5 (show wRec.S1.reg .r14 = some (.var 20) by decide +kernel), tmpl_reg hl5 (show wRec.S1.reg .rcx = some (.lit 6) by decide +kernel), h.words.align, a3⟩

#guard_axioms record

end ProverAsm.Bus.X64.Table.Prove.Claim
