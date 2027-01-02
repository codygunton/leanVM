module

import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverAsm.Commit.X64.Rows.DispSite
public import ProverAsm.Commit.X64.Rows.CosetBuf
public import ProverAsm.Bus.X64.TableInputs.Powers

/-!
# `rows` of a codeword that keeps nothing: the link to `Rebuild::run`'s dispatch

At 583 the frame and the blocks hold what the job's theorem asks (`RbSite.rbJob`), so the dispatch runs to 729
(`RbSite.run`), where each word of the sub-blocks' rows is in its buffer.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort MemoryAbort)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Rebuild (RbArgs)
open ProverX64V3Clmul.Ntt.RowsDisp (runSite RbJob RunPre RunEnd)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S N start deep maxG nl n : Nat} {σ0 σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat}
  {ev tb : BitVec 64} {m0 : MachineData} {cap : Nat} {L : List (BitVec 64 × Nat)} {cs : List Coset}
  {g : Nat → BitVec 64} {st1 st : MachineState}

/-- The blocks at 583: the rows built, and those of `L`. -/
abbrev rbL (ps : List Nat) (N deep n : Nat) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) :
    List (BitVec 64 × Nat) := (g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)) :: L

/-- **The facts at 583**: the cut, its blocks, and the record since the entry. -/
structure RbSite (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (N start deep maxG nl n : Nat) (lane : Nat → Array K) (msg : List K) (ps : List Nat) (m0 : MachineData)
    (L : List (BitVec 64 × Nat)) (cap : Nat) (cs : List Coset) (g : Nat → BitVec 64) (st1 : MachineState)
    (σ : RtState) : Prop where
  reb : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0
  ok : RebuildOk N start deep maxG nl n msg.length
  tot : totOf (subsOf ps (N - deep)).length n (N - deep) < 2 ^ 60
  cut : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nT (AtNT rt σ0 m0 N start deep maxG nl n ps) g st1 (rtRel σ0.own)
  rebT : RebT rt σ0 m0 N start deep maxG nl n ps L cap cs g st1.data
  site : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 (rbL ps N deep n L g) σ sc.lines
    (rbL ps N deep n L g) (InRange (reg m0 .rdi) 24) st1.data.dmem

/-- The job. -/
abbrev rbX (N start deep maxG nl n : Nat) (msg : List K) (ps : List Nat) (m0 : MachineData) (cs : List Coset)
    (ev tb : BitVec 64) (g : Nat → BitVec 64) : RbArgs :=
  rebuildJob (rspOf m0 - BitVec.ofNat 64 608) N start deep maxG nl n msg (subsOf ps (N - deep)) cs (reg m0 .rcx) (reg m0 .rsi)
    ev tb (g 41) (g 54)

namespace RbSite
variable (h : RbSite k rt S σ0 T pool wp cell sc N start deep maxG nl n lane msg ps m0 L cap cs g st1 σ)
include h

/-- A ghost that the plan fixes. -/
theorem fx {j : Nat} {v : BitVec 64}
    (hj : (j, v) ∈ fixR N start deep maxG nl n ps.length (subsOf ps (N - deep)).length) : g j = v := h.rebT.fix _ hj

/-- A word of the frame that the cut knows. -/
theorem word {o : Nat} {y : Sym} {v : BitVec 64} (hv : (⟨0, o, 8, y⟩ : Write) ∈ nT.words) (ho : o + 8 ≤ 616)
    (he : y.eval (nT.envAt k g st1.data) = v) :
    UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o) v.toNat := by
  rw [← he]
  refine known_usize h.cut h.cut.m hv ?_ ho fun i _ => rfl
  show (nT.regions g)[0]? = _
  rw [← base17 h.cut]
  rfl

theorem num {o : Nat} {y : Sym} {v : Nat} (hv : (⟨0, o, 8, y⟩ : Write) ∈ nT.words) (ho : o + 8 ≤ 616)
    (he : y.eval (nT.envAt k g st1.data) = BitVec.ofNat 64 v) (hlt : v < 2 ^ 64) :
    UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o) v := by
  have h := h.word hv ho he
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h

theorem ptr {o a : Nat} (hv : (⟨0, o, 8, .ptr 0 (a : Int)⟩ : Write) ∈ nT.words) (ho : o + 8 ≤ 616) :
    UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o)
      (off (rspOf m0 - BitVec.ofNat 64 608) a).toNat := h.word hv ho (by
  show (nT.envAt k g st1.data).base 0 + BitVec.ofInt 64 (a : Int) = _
  rw [Env.base_eq (show (nT.envAt k g st1.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) by
    show (nT.regions g)[0]? = _
    rw [← base17 h.cut]
    rfl)]
  rfl)

theorem shape : (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Shape := by
  obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, h0, -, hs, hlt, -⟩ := h.site.pre
  exact rebuildJob_shape h.ok h0 hs hlt h.rebT.cos

omit [Host] h in
/-- The block of the rows built. -/
theorem mem_out : (g 54, 8 * totOf (subsOf ps (N - deep)).length n (N - deep)) ∈ rbL ps N deep n L g := List.mem_cons_self

theorem mem_rec : (g 41, 48 * cap) ∈ rbL ps N deep n L g :=
  List.mem_cons_of_mem _ (h.rebT.perm.mem_iff.mpr List.mem_cons_self)

theorem mem_cos {c : Coset} (hc : c ∈ cs) : c.blk ∈ rbL ps N deep n L g :=
  List.mem_cons_of_mem _ (h.rebT.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))))

omit [Host] h in
theorem out_in : ∀ q, (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q →
    InRange (g 54) (8 * totOf (subsOf ps (N - deep)).length n (N - deep)) q := fun q hq => by
  have e : (subsOf ps (N - deep)).length * 2 ^ (N - deep) * n = totOf (subsOf ps (N - deep)).length n (N - deep) := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (N - deep))]
  rw [← e]
  exact hq

omit [Host] h in
theorem out_mem : ∀ q, (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q →
    ∃ b ∈ rbL ps N deep n L g, InRange b.1 b.2 q := fun q hq => ⟨_, mem_out, out_in q hq⟩

/-- A byte of another block is not the output's. -/
theorem not_out {b : BitVec 64 × Nat} (hb : b ∈ L) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬(rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q := fun hx => by
  have hla := h.site.since.disp.1.2.1
  have hn : ∀ b ∈ rbL ps N deep n L g, NoWrap b.1 b.2 := fun b hb => (hla.2.2 b (h.site.live b hb)).2.1
  exact not_both_of_apart ((List.pairwise_cons.mp h.rebT.blks.apart).1 b hb) (hn _ mem_out)
    (hn b (List.mem_cons_of_mem _ hb)) (out_in q hx) hq

/-- **Each region of the job's words and tables is one that the claims may read.** -/
theorem rs_ok {nt : Nat} (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N) :
    ∀ r ∈ (rbX N start deep maxG nl n msg ps m0 cs ev tb g).rs, NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
      (h.site.call nt).Reads runSite (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q := by
  have hC := h.site.ctx
  have hsh := h.shape (ev := ev) (tb := tb)
  have hla := h.site.since.disp.1.2.1
  have hO : ∀ q, (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q →
      ∃ b ∈ rbL ps N deep n L g, InRange b.1 b.2 q := out_mem
  have hR : ProverAsm.Statement.TablesAt m0 S runLayersTables ∧ RegionsRo σ0 m0 S
      (rowsRegions m0 msg.length ps.length ev tb N) (ProverAsm.Statement.tableRegions runLayersTables) := by
    obtain ⟨-, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, ht, -, -, hR, -⟩ := h.site.pre
    obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN hN'
    exact ⟨ht, hR⟩
  obtain ⟨hmN, hmT⟩ := table_mine hC hN hR.1 hR.2
  have fr : ∀ o c, 0 < c → 16 ≤ o → o + c ≤ 616 →
      (∀ x ∈ runSite.wr ++ runSite.pre, 0 < x.2 ∧ x.1 + x.2 ≤ 616 ∧ (x.1 + x.2 ≤ o ∨ o + c ≤ x.1)) →
      NoWrap (off (rspOf m0 - BitVec.ofNat 64 608) o) c ∧ ∀ q, InRange (off (rspOf m0 - BitVec.ofNat 64 608) o) c q →
        (h.site.call nt).Reads runSite (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q :=
    fun o c h0 h1 h2 h3 => h.site.frame h0 h1 h2 h3
  have rgn : ∀ r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++
      ProverAsm.Statement.tableRegions runLayersTables).tail, (∀ i < r.2, Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i)) →
      NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
        (h.site.call nt).Reads runSite (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q := fun r hr hm => by
    obtain ⟨h1, h2⟩ := h.site.region hO hN hr fun i hi => (hm i hi).1
    exact ⟨h1, fun q hq => .inr (h2 q hq)⟩
  -- a part of a block
  have blk : ∀ {b : BitVec 64 × Nat}, b ∈ L → ∀ o c, 0 < c → o + c ≤ b.2 → NoWrap (off b.1 o) c ∧
      ∀ q, InRange (off b.1 o) c q →
        (h.site.call nt).Reads runSite (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q := fun {b} hb o c h0 hle => by
    have hbL : b ∈ rbL ps N deep n L g := List.mem_cons_of_mem _ hb
    obtain ⟨e1, -, e3⟩ := sub_range (hla.2.2 b (h.site.live b hbL)).2.1 hle h0
    exact ⟨e1, fun q hq => .inr (h.site.farBlock hbL (e3 q hq) (h.not_out hb (e3 q hq)))⟩
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr 152 64 (by decide) (by decide) (by decide) (by decide)
    · exact fr 224 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 104 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 376 72 (by decide) (by decide) (by decide) (by decide)
    · exact fr 96 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 144 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 112 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 248 8 (by decide) (by decide) (by decide) (by decide)
    · refine ⟨h.site.more.scratchIndex.2.1, fun q hq => ?_⟩
      obtain ⟨h1, h2⟩ := h.site.more.ro (addrOf scratchTlsIndexLabel, 16)
        (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) q hq
      exact .inr (h.site.far hO h1 h2)
    · have e : (rbX N start deep maxG nl n msg ps m0 cs ev tb g).msg.size = msg.length := List.size_toArray
      rw [e]
      refine rgn (reg m0 .rcx, 8 * msg.length) ?_ fun i hi =>
        h.reb.toArmPre.mine h.site.stack (x := (reg m0 .rcx, 8 * msg.length)) (by simp [objs]) hi
      rw [rowsRegions, List.cons_append, List.cons_append, List.cons_append, List.tail_cons]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · have hx : (∀ i < r.2, Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i)) ∧
          r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++
            ProverAsm.Statement.tableRegions runLayersTables).tail := by
        rw [rowsRegions, List.cons_append, List.cons_append, List.cons_append, List.tail_cons]
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨hmN r hr, List.mem_append_left _ (List.mem_append_right _ hr)⟩
        · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hr
          exact ⟨hmT t ht', List.mem_append_right _ hr⟩
      exact rgn r hx.2 hx.1
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hi : i < cs.length := List.mem_range.mp hi
      have := h.rebT.len
      exact blk (h.rebT.perm.mem_iff.mpr List.mem_cons_self) (48 * i) 48 (by decide) (by show _ ≤ 48 * cap; omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have hi : i < cs.length := List.mem_range.mp hi
    have hlp : (rbX N start deep maxG nl n msg ps m0 cs ev tb g).lp i = cs[i].q := dite_eq_left hi
    have hrun := (h.rebT.cos.get.2.2.2.2 i hi).1
    have hle := run_le hrun
    have hlen : ((rbX N start deep maxG nl n msg ps m0 cs ev tb g).live i).length = cs[i].r := by
      have : (rbX N start deep maxG nl n msg ps m0 cs ev tb g).live i = _ := dite_eq_left hi
      rw [this, List.length_map, List.length_take, List.length_drop]
      omega
    have h1 := blk (b := cs[i].blk) (h.rebT.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.getElem_mem hi))))) 0 (8 * cs[i].r) (by have := hrun.1; omega)
      (by show _ ≤ 8 * cs[i].r; omega)
    rw [show off cs[i].blk.1 0 = cs[i].q from BitVec.add_zero _] at h1
    dsimp only
    rw [hlp, hlen]
    exact h1

/-- **The job's words are in memory.** -/
theorem words (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N) :
    (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Words st1.data.dmem := by
  have hC := h.site.ctx
  have hW := h.reb
  have hR : ProverAsm.Statement.TablesAt m0 S runLayersTables ∧ RegionsRo σ0 m0 S
      (rowsRegions m0 msg.length ps.length ev tb N) (ProverAsm.Statement.tableRegions runLayersTables) := by
    obtain ⟨-, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, ht, -, -, hR, -⟩ := h.site.pre
    obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN hN'
    exact ⟨ht, hR⟩
  obtain ⟨hmN, hmT⟩ := table_mine hC hN hR.1 hR.2
  have hc : Std1 nT = true := by decide +kernel
  have hkeep : ∀ q, Mine [] σ0 S m0 q → st1.data.dmem.get? q = m0.dmem.get? q :=
    fun q hq => mine_kept hC h.cut (std1_dirty hc) hq
  have hoo : ∀ a b : Nat, off (off (rspOf m0 - BitVec.ofNat 64 608) a) b = off (rspOf m0 - BitVec.ofNat 64 608) (a + b) :=
    fun a b => addr_add _ _ _
  have hN63 := hW.N_le
  have hdN := hW.deep_le
  have hsd := hW.start_le
  have hn64 : n < 2 ^ 64 := hW.toArmPre.cwn.1
  have hlen64 : msg.length < 2 ^ 64 := by rw [← hW.msgLen]; exact (reg m0 .r8).isLt
  have hnl : nl < 2 ^ 64 := hW.lanesAt.1
  have hcl := hW.toArmPre.cnt_lt
  have hwc := length_subsOf ps (N - deep)
  have hcs := h.rebT.cos.get
  have hw0 : 0 < (subsOf ps (N - deep)).length := dedupConsec_pos (by simpa using hW.toArmPre.ps0)
  have hsl : n * 2 ^ (N - deep) < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hw0) h.tot
  have e8 : (Sym.var 8).eval (nT.envAt k g st1.data) = BitVec.ofNat 64 msg.length := by
    rw [← hW.msgLen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact h.cut.fixed.regs .r8
  have e2 : (Sym.var 2).eval (nT.envAt k g st1.data) = reg m0 .rcx := h.cut.fixed.regs .rcx
  have back : ∀ {a v : BitVec 64}, UsizeAt st1.data.dmem a v.toNat → KeccakF.WordAt st1.data.dmem a v :=
    fun h => ProverAsm.Bus.X64.TableInputs.wordAt_of_usizeAt h
  have backN : ∀ {a : BitVec 64} {v : Nat}, v < 2 ^ 64 → UsizeAt st1.data.dmem a v →
      KeccakF.WordAt st1.data.dmem a (BitVec.ofNat 64 v) := fun hv h => back (by
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  have hp2 : ∀ x ≤ 63, 2 ^ x < 2 ^ 64 := fun x hx => Nat.pow_lt_pow_right (by decide) (by omega)
  have e56 : UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) 248) (n * 2 ^ (N - deep)) :=
    h.num (y := .var 56) (by decide) (by decide) h.rebT.g56 (by omega)
  have e176 : UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) 176) (reg m0 .rsi).toNat :=
    h.word (y := .ptr 2 0) (by decide) (by decide) (by
      show (nT.envAt k g st1.data).base 2 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (region1_eq h.cut hc (by decide))]
      exact BitVec.add_zero _)
  have eo : ∀ (a b : Nat) {v : Nat}, UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) (a + b)) v →
      UsizeAt st1.data.dmem (off (off (rspOf m0 - BitVec.ofNat 64 608) a) b) v := fun a b v hv => by rw [hoo]; exact hv
  have g22 : g 22 = BitVec.ofNat 64 n := h.fx (by simp [fixR, fixN])
  have g23 : g 23 = BitVec.ofNat 64 (N - deep) := h.fx (by simp [fixR, fixN])
  have g25 : g 25 = BitVec.ofNat 64 deep := h.fx (by simp [fixR, fixN])
  have g38 : g 38 = BitVec.ofNat 64 start := h.fx (by simp [fixR, fixN])
  have g40 : g 40 = BitVec.ofNat 64 nl := h.fx (by simp [fixR, fixN])
  have g58 : g 58 = BitVec.ofNat 64 (2 ^ (deep - start)) := h.fx (by simp [fixR, fixN])
  have hself : ∀ o : Nat, off (rspOf m0 - BitVec.ofNat 64 608) 376 + 24#64 + BitVec.ofNat 64 o =
      off (rspOf m0 - BitVec.ofNat 64 608) (400 + o) := fun o => by
    rw [off, off, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add, addr_add]
    exact congrArg (fun x => rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 x) (by omega)
  have hst0 : off (rspOf m0 - BitVec.ofNat 64 608) 376 + 24#64 = off (rspOf m0 - BitVec.ofNat 64 608) 400 := addr_add _ _ _
  exact
    { e0 := eo 152 0 (h.ptr (o := 152) (a := 224) (by decide) (by decide))
      e8 := eo 152 8 (h.ptr (o := 160) (a := 104) (by decide) (by decide))
      e16 := eo 152 16 (h.ptr (o := 168) (a := 376) (by decide) (by decide))
      e24 := eo 152 24 e176
      e32 := eo 152 32 (h.ptr (o := 184) (a := 96) (by decide) (by decide))
      e40 := eo 152 40 (h.ptr (o := 192) (a := 144) (by decide) (by decide))
      e48 := eo 152 48 (h.ptr (o := 200) (a := 112) (by decide) (by decide))
      e56 := eo 152 56 (h.ptr (o := 208) (a := 248) (by decide) (by decide))
      rows := h.num (y := .var 58) (by decide) (by decide) g58 (hp2 (deep - start) (by omega))
      n := h.num (y := .var 22) (by decide) (by decide) g22 hn64
      recs := eo 376 8 (h.word (o := 384) (y := .var 41) (by decide) (by decide) rfl)
      cnt := eo 376 16 (h.num (o := 392) (y := .var 52) (by decide) (by decide) h.rebT.g52 (by
        show cs.length < _
        omega))
      stage := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hnl, ?_, ?_, hn64⟩
        · show KeccakF.WordAt _ (off (rspOf m0 - BitVec.ofNat 64 608) 376 + 24#64) _
          rw [hst0]
          exact back (h.word (y := .var 2) (by decide) (by decide) e2)
        · show KeccakF.WordAt _ (off (rspOf m0 - BitVec.ofNat 64 608) 376 + 24#64 + BitVec.ofNat 64 8)
            (BitVec.ofNat 64 msg.toArray.size)
          rw [hself, List.size_toArray]
          exact backN hlen64 (h.num (y := .var 8) (by decide) (by decide) e8 hlen64)
        · show KeccakF.WordAt _ (off (rspOf m0 - BitVec.ofNat 64 608) 376 + 24#64 + BitVec.ofNat 64 16) (BitVec.ofNat 64 nl)
          rw [hself]
          exact backN hnl (h.num (y := .var 40) (by decide) (by decide) g40 hnl)
        · show KeccakF.WordAt _ (off (rspOf m0 - BitVec.ofNat 64 608) 376 + 24#64 + BitVec.ofNat 64 24)
            (BitVec.ofNat 64 (N - start - (deep - start)))
          rw [hself, show N - start - (deep - start) = N - deep by omega]
          exact backN (by omega) (h.num (y := .var 23) (by decide) (by decide) g23 (by omega))
        · show KeccakF.WordAt _ (off (rspOf m0 - BitVec.ofNat 64 608) 376 + 24#64 + BitVec.ofNat 64 32)
            (BitVec.ofNat 64 (2 ^ (N - start)))
          rw [hself]
          exact backN (hp2 _ (by omega)) (h.num (y := .var 61) (by decide) (by decide) h.rebT.g61 (hp2 _ (by omega)))
        · show KeccakF.WordAt _ (off (rspOf m0 - BitVec.ofNat 64 608) 376 + 24#64 + BitVec.ofNat 64 40) (BitVec.ofNat 64 n)
          rw [hself]
          exact backN hn64 (h.num (y := .var 22) (by decide) (by decide) g22 hn64)
        · show msg.toArray.size < _
          rw [List.size_toArray]
          exact hlen64
        · show N - start - (deep - start) < _
          omega
        · exact hp2 (N - start) (by omega)
      deep := h.num (y := .var 25) (by decide) (by decide) g25 (by show deep < _; omega)
      start := h.num (y := .var 38) (by decide) (by decide) g38 (by show start < _; omega)
      out := h.word (y := .var 54) (by decide) (by decide) rfl
      sub := e56
      msg := ⟨hW.words.1, fun i hi => by
        have hi' : i < 8 * msg.length := by rwa [Twiddle.length_flatMap_toBytes] at hi
        show st1.data.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i) = _
        rw [hkeep (reg m0 .rcx + BitVec.ofNat 64 i) (hW.toArmPre.mine h.site.stack (x := (reg m0 .rcx, 8 * msg.length)) (by simp [objs]) hi')]
        exact hW.words.2 i hi⟩
      table := hN.agree fun r hr i hi => hkeep _ (hmN r hr i hi)
      tabs := fun t ht' i hi => by
        rw [hkeep _ (hmT t ht' i hi)]
        exact (hR.1 t ht').1.1 i hi
      coset := fun i hi => by
        have hi : i < cs.length := hi
        have hlp : (rbX N start deep maxG nl n msg ps m0 cs ev tb g).lp i = cs[i].q := dite_eq_left hi
        have hrun := (hcs.2.2.2.2 i hi).1
        have hle := run_le hrun
        have eL : (rbX N start deep maxG nl n msg ps m0 cs ev tb g).live i =
          (((subsOf ps (N - deep)).drop cs[i].lo).take cs[i].r).map (· % 2 ^ (deep - start)) := dite_eq_left hi
        have hlen : ((rbX N start deep maxG nl n msg ps m0 cs ev tb g).live i).length = cs[i].r := by
          rw [eL, List.length_map, List.length_take, List.length_drop]
          omega
        have eS : (rbX N start deep maxG nl n msg ps m0 cs ev tb g).start i = cs[i].lo := dite_eq_left hi
        have eC : (rbX N start deep maxG nl n msg ps m0 cs ev tb g).coset i =
            (subsOf ps (N - deep)).getD cs[i].lo 0 / 2 ^ (deep - start) := by
          show (subsOf ps (N - deep)).getD (if h : i < cs.length then cs[i].lo else 0) 0 / _ = _
          rw [dite_eq_left hi]
        have hr : ∀ u (hu : u < 6), UsizeAt st1.data.dmem (off (off (g 41) (48 * i)) (8 * u))
            ((recordW (deep - start) (subsOf ps (N - deep)) cs[i]).getD u 0) := h.rebT.recs i hi
        exact
          { lo := by rw [eS]; exact hr 0 (by decide)
            hi := by rw [eS, hlen]; exact hr 1 (by decide)
            coset := by rw [eC]; exact hr 2 (by decide)
            lp := by rw [hlp]; exact hr 4 (by decide)
            len := by rw [hlen]; exact hr 5 (by decide)
            live := fun j hj => by
              rw [hlen] at hj
              have e : ((rbX N start deep maxG nl n msg ps m0 cs ev tb g).live i)[j] =
                  (subsOf ps (N - deep)).getD (cs[i].lo + j) 0 % 2 ^ (deep - start) := by
                simp only [eL, List.getElem_map, List.getElem_take, List.getElem_drop]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
                rfl
              rw [e, hlp]
              exact h.rebT.rows cs[i] (List.getElem_mem hi) j hj } }

/-- **The job at the site.** -/
theorem rbJob {kb ka kf kr kl N0 : Nat} (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N)
    (hkb : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure02.code kb)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hkl : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kl)
    (hlay : ProverAsm.Commit.X64.RunLayers.Wide.RunLayersLive N0)
    (hent : Kraken.label! runSite.tramp = Host.addrOf (kb + 0)) :
    RbJob runSite (h.site.call (2 ^ (N - deep) / 8)) (rbX N start deep maxG nl n msg ps m0 cs ev tb g) kb ka kf kr kl N0 := by
  have hrs := h.rs_ok (nt := 2 ^ (N - deep) / 8) hN
  have hla := h.site.since.disp.1.2.1
  have hob := hla.2.2 _ (h.site.live _ mem_out)
  have hT : ProverAsm.Statement.TablesAt m0 S runLayersTables := by
    obtain ⟨-, -, -, -, ev', tb', -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := h.site.pre
    exact ht
  have hix := h.site.more.ro (addrOf scratchTlsIndexLabel, 16)
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have e : (subsOf ps (N - deep)).length * 2 ^ (N - deep) * n = totOf (subsOf ps (N - deep)).length n (N - deep) := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (N - deep))]
  exact
    { code := hkb
      reserve := hka
      grow := hkf
      register := hkr
      fill := hkl
      layers := hlay
      entry := hent
      data := rfl
      cnt := rfl
      shape := h.shape
      nw := fun r hr => (hrs r hr).1
      aligned := fun t ht => (hT t ht).1.2
      words := h.words hN
      reads := fun q ⟨r, hr, hq⟩ => (hrs r hr).2 q hq
      outNw := by
        show NoWrap (g 54) (8 * ((subsOf ps (N - deep)).length * 2 ^ (N - deep) * n))
        rw [e]
        exact hob.2.1
      outAl := by
        obtain ⟨_, -, -, hnb⟩ := h.rebT.blks
        exact (hnb _ List.mem_cons_self).2.1
      tls := by
        refine ⟨fun j hj => (h.site.since.byte h.site.pre (hix _ (inRange_ofNat hj (by show 16 ≤ 2 ^ 64; decide))).1).1,
          h.site.more.scratchIndex.2.1, h.site.more.scratchIndex.2.2.of_agree fun j hj =>
            h.site.since.keeps h.site.pre h.site.wr (hix _ ?_).1⟩
        rw [BitVec.add_assoc]
        show InRange _ _ (_ + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j))
        rw [← BitVec.ofNat_add]
        exact inRange_ofNat (by show 8 + j < 16; omega) (by show 16 ≤ 2 ^ 64; decide)
      dtp := h.site.more.dtpoff
      cxa := h.site.more.cxa
      small := by
        show 2 ^ (deep - start) * 16 < 2 ^ 55
        have := Nat.pow_le_pow_right (n := 2) (by decide) h.ok.few
        omega }

/-- The words of the frame that the head reads. -/
theorem runPre : RunPre (h.site.call (2 ^ (N - deep) / 8)) (rbX N start deep maxG nl n msg ps m0 cs ev tb g) st1.data := by
  have hN63 := h.reb.N_le
  have hcl := h.reb.toArmPre.cnt_lt
  refine ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt (h.num (o := 24) (y := .var 60) (by decide) (by decide) h.rebT.g60
    (by show N - deep < _; omega)), ?_⟩
  have hv : reg st1.data .rbp = BitVec.ofNat 64 ps.length := (h.cut.m.regs .rbp (.var 59) rfl).trans h.rebT.g59
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show WordAt _ (off (rspOf m0 - BitVec.ofNat 64 608) 616) 8 _
  rw [AtJob.arg_addr]
  exact h.reb.toArmPre.cnt.of_agree fun j hj => h.site.since.keeps h.site.pre h.site.wr
    (h.site.more.argByte _ (inRange_ofNat hj (by decide)))

/-- The number of batches is a task count. -/
theorem batches : 2 ^ (N - deep) / 8 ≤ 2 ^ 62 := by
  have hN63 := h.reb.N_le
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show N - deep ≤ 63 by omega)
  omega

/-- RSP at 583. -/
theorem rsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 608 + 8#64 := by
  refine (h.cut.m.regs .rsp (.ptr 0 8) rfl).trans ?_
  show (nT.envAt k g st1.data).base 0 + BitVec.ofInt 64 8 = rspOf m0 - BitVec.ofNat 64 608 + 8#64
  rw [Env.base_eq (show (nT.envAt k g st1.data).regions[0]? = some (g 17, 616) from rfl), base17 h.cut]
  rfl

/-- **The store that opens the dispatch is reached** from 583, with two batches and two threads or more. -/
theorem opened {kb ka kf kr kl N0 Sd Sc : Nat} (hp : Placed code k) (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N)
    (hE : RowsEnv rt S cell (sc.tbs 0) sc.off ka kf kr N0 Sd Sc)
    (hkb : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure02.code kb)
    (hkl : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kl)
    (hent : Kraken.label! runSite.tramp = Host.addrOf (kb + 0)) (hT : 2 ≤ T) (hn : 2 ≤ 2 ^ (N - deep) / 8) :
    Eventually (step1 Host.exe) (fun o => ∃ σ' m1,
      ProverX64V3Clmul.Ntt.RowsDisp.PoolSite runSite (h.site.call (2 ^ (N - deep) / 8)) sc.lines σ' m1 ∧
      o.pc = Host.addrOf (k + runSite.opens) ∧
      ProverX64V3Clmul.Ntt.RowsDisp.Opened runSite (h.site.call (2 ^ (N - deep) / 8)) m1 o.data) st1 := by
  have hO : ∀ q, (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q →
      ∃ b ∈ rbL ps N deep n L g, InRange b.1 b.2 q := out_mem
  exact ProverX64V3Clmul.Ntt.RowsDisp.run_opened hp (h.site.site h.batches (by decide))
    (h.site.since.taskOk h.site.pre h.site.more) (h.site.since.headOk h.site.pre h.site.more h.site.wr)
    (h.rbJob hN hkb hE.reserve hE.grow hE.register hkl hE.layers hent) (h.site.outOk hO) (h.site.outRo (by decide) hO)
    hE.tlsStack hE.tls hE.lib h.cut.pc rfl h.rsp h.rebT.df h.runPre hT hn

/-- **The dispatch runs** from 583 to 729, or to a failed allocation, or to the C library's `abort` where a claim on a worker registers a destructor. -/
theorem run {kb ka kf kr kl N0 Sd Sc : Nat} (hp : Placed code k) (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N)
    (hE : RowsEnv rt S cell (sc.tbs 0) sc.off ka kf kr N0 Sd Sc)
    (hkb : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure02.code kb)
    (hkl : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kl)
    (hent : Kraken.label! runSite.tramp = Host.addrOf (kb + 0)) (hb1 : rt.budget + 448 ≤ Sd)
    (hb2 : rt.budget + N0 + 368 ≤ Sd) (hb3 : 504 ≤ Sd) :
    Eventually (step1 Host.exe) (fun st => MemoryAbort st ∨ RunEnd (h.site.call (2 ^ (N - deep) / 8))
      (rbX N start deep maxG nl n msg ps m0 cs ev tb g) k st1.data st) st1 := by
  have hO : ∀ q, (rbX N start deep maxG nl n msg ps m0 cs ev tb g).Out q →
      ∃ b ∈ rbL ps N deep n L g, InRange b.1 b.2 q := out_mem
  exact (ProverX64V3Clmul.Ntt.RowsDisp.run_dispatch hp (h.site.site h.batches (by decide))
    (h.site.since.taskOk h.site.pre h.site.more) (h.site.since.headOk h.site.pre h.site.more h.site.wr)
    (h.rbJob hN hkb hE.reserve hE.grow hE.register hkl hE.layers hent) (h.site.outOk hO) (h.site.outRo (by decide) hO)
    (h.site.argOk hO) hE.tlsStack hE.claimStack hb1 hb2 hb3 hE.tls hE.lib hE.drain h.cut.pc rfl h.rsp h.rebT.df h.runPre).mono
      fun st hst => hst.imp (.imp_left fun hc => ProverX64V3Clmul.Runtime.AllocAbort.of_stop (hc.alloc ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits)) id

end RbSite

end

#guard_axioms RbSite.opened
#guard_axioms RbSite.run

end

end ProverAsm.Commit.X64.Rows
