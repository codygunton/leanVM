module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-! The SegRun lane's σ generator (part a2's, `Serial/A2`): for each walk's leaf, a candidate
substitution `σ` and the failing parts of its edge check; `emit` prints the explicit `σ…` lists the
edge checks take. Not a module of the build: copy it next to the walks' module, edit the
`#eval`s for the walks at hand, and run it in the Lean server (never in a build: `#eval` dumps
in builds were oom-killed). -/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Explore

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

public meta section

def ppW : Width → String
  | .W8 => ".W8" | .W16 => ".W16" | .W32 => ".W32" | .W64 => ".W64"

def ppB : BinOp → String := fun o => "." ++ ((reprStr o).splitOn ".").getLast!
def ppU : UnOp → String
  | .zext w => s!"(.zext {ppW w})" | .sext w => s!"(.sext {ppW w})"
  | .bytes t n => s!"(.bytes {t} {n})"
  | o => "." ++ ((reprStr o).splitOn ".").getLast!

mutual
partial def ppS : Sym → String
  | .lit n => s!"(.lit {n})"
  | .reg r => s!"(.reg .{((reprStr r).splitOn ".").getLast!})"
  | .var i => s!"(.var {i})"
  | .ptr r o => s!"(.ptr {r} ({o}))"
  | .label l => s!"(.label {repr l})"
  | .load r o n => s!"(.load {r} {o} {n})"
  | .loadx r o i n => s!"(.loadx {r} {o} {ppS i} {n})"
  | .retAddr => ".retAddr"
  | .vreg r j => s!"(.vreg .{((reprStr r).splitOn ".").getLast!} {j})"
  | .bin o w a b => s!"(.bin {ppB o} {ppW w} {ppS a} {ppS b})"
  | .un o w a => s!"(.un {ppU o} {ppW w} {ppS a})"
  | .tern o w a b c => s!"(.tern .{((reprStr o).splitOn ".").getLast!} {ppW w} {ppS a} {ppS b} {ppS c})"
  | .ite c a b => s!"(.ite {ppC c} {ppS a} {ppS b})"
partial def ppC : SBool → String
  | .lit b => s!"(.lit {b})"
  | .not b => s!"(.not {ppC b})"
  | .and b c => s!"(.and {ppC b} {ppC c})"
  | .or b c => s!"(.or {ppC b} {ppC c})"
  | .beq b c => s!"(.beq {ppC b} {ppC c})"
  | .ite c a b => s!"(.ite {ppC c} {ppC a} {ppC b})"
  | .cmp o w a b => s!"(.cmp .{((reprStr o).splitOn ".").getLast!} {ppW w} {ppS a} {ppS b})"
  | .msb w a => s!"(.msb {ppW w} {ppS a})"
  | b => reprStr b
end

def cut (s : String) (n : Nat := 400) : String := if s.length ≤ n then s else (String.ofList (s.toList.take n)) ++ "…"

/-- `B`'s base ghost of region `r`. -/
def baseOf (B : Cut2) (r : Nat) : Option Nat := (B.rs[r]?).map (·.1)

/-- Candidates: each ghost's values from `B`'s registers, vector registers, words, aliases. -/
def addC (σ : List (Nat × Sym)) (j : Nat) (v : Sym) : List (Nat × Sym) :=
  if j < 45 || v == .var j || (σ.lookup j).isSome then σ else σ ++ [(j, v)]

/-- A candidate `σ` for the leaf `S` of `A` at `B`; ghosts in `ex` are the callee's. -/
def infer (A B : Cut2) (S : SState) (ex : List Nat := []) (clim : List (Nat × Nat × Nat) := []) :
    List (Nat × Sym) := Id.run do
  -- ghosts some template position already gives unchanged: never bound
  let mut keep : List Nat := []
  for w in B.words do
    match w.v with
    | .var j =>
      match rmap [] [] A.toCut B.toCut w.r with
      | some r' => if findWrite r' w.off (S.mem ++ S.known) == some (.var j, 0) then keep := j :: keep
      | none => pure ()
    | _ => pure ()
  for (r, e) in B.regs do
    match e with
    | .var j => if S.reg r == some (.var j) && !ex.contains j then keep := j :: keep
    | _ => pure ()
  let mut σ : List (Nat × Sym) := []
  let ok (j : Nat) : Bool := !keep.contains j && !ex.contains j
  for w in B.words do
    match w.v with
    | .var j =>
      if ok j then
        match rmap σ [] A.toCut B.toCut w.r with
        | some r' =>
          let inC := clim.any fun q => q.1 == r' && decide (q.2.1 ≤ w.off) && decide (w.off < q.2.2)
          if !inC then
            match findWrite r' w.off (S.mem ++ S.known) with
            | some (v, 0) => σ := addC σ j v
            | _ => pure ()
        | none => pure ()
    | _ => pure ()
  for (r, e) in B.regs do
    match e, S.reg r with
    | .var j, some v => if ok j then σ := addC σ j v
    | .ptr k o, some v =>
      match baseOf B k with
      | some j => if ok j then σ := addC σ j (if o = 0 then v else .bin .sub .W64 v (.lit o.toNat))
      | none => pure ()
    | _, _ => pure ()
  for (r, ls) in B.vregs do
    match S.vreg r with
    | some ls' =>
      for (x, j) in ls.zipIdx do
        match x with
        | .var k => if ok k then σ := addC σ k (vlaneAt ls' j)
        | _ => pure ()
    | none => pure ()
  for (x, r, o) in B.aliases do
    match baseOf B r with
    | some j =>
      if ok j then
        match tsub σ [] A.toCut B.toCut x with
        | some x' =>
          σ := addC σ j (if o = 0 then x' else if o > 0 then .bin .sub .W64 x' (.lit o.toNat)
            else .bin .add .W64 x' (.lit (-o).toNat))
        | none => pure ()
    | none => pure ()
  return σ

/-- The first `p` regions that map. -/
def pOf (σ : List (Nat × Sym)) (A B : Cut2) : Nat :=
  ((List.range B.rs.length).takeWhile fun r => (rmap σ [] A.toCut B.toCut r).isSome).length

/-- The writes' ranges, by region, whole. -/
def limOf (A : Cut2) (S : SState) : List (Nat × Nat × Nat) :=
  let rs := (S.mem.map (·.r)).eraseDups
  rs.map fun r => if r = 0 then (0, 0, frameSize + 8) else (r, 0, sizeAt A.toCut r)

def report (A B : Cut2) (S : SState) : String := Id.run do
  let σ := infer A B S
  let p := pOf σ A B
  let lim := limOf A S
  let mut out := s!"  σ := [{", ".intercalate (σ.map fun (j, v) => s!"({j}, {cut (ppS v) 300})")}]  p := {p}  lim := {lim}\n"
  for q in B.regs do
    if !regOk σ [] A.toCut B.toCut S q then
      out := out ++ s!"  REG {reprStr q.1}: want {cut (ppS q.2) 200} have {cut ((S.reg q.1).map ppS |>.getD "none") 200}\n"
  for q in B.vregs do
    if !vregOk σ [] A.toCut B.toCut S q then out := out ++ s!"  VREG {reprStr q.1}\n"
  for w in B.words do
    if !wordOk σ [] A.toCut B.toCut S w then
      let r' := rmap σ [] A.toCut B.toCut w.r
      let have_ := r'.bind fun r' => findWrite r' w.off (S.mem ++ S.known)
      out := out ++ s!"  WORD r{w.r}+{w.off}:{w.n} want {cut (ppS w.v) 160} map {r'} have {cut ((have_.map fun (v, i) => s!"{ppS v}@{i}").getD "none") 200}\n"
  if !inherits σ [] A.toCut B.toCut p then out := out ++ "  INHERITS\n"
  if !roOk σ [] A.toCut B.toCut p then out := out ++ "  RO\n"
  if !bornOk σ [] A B p then out := out ++ "  BORN\n"
  if !labelsOk σ [] A B then out := out ++ "  LABELS\n"
  if !((A.dirty ++ lim).all (covered σ [] A B)) then out := out ++ "  COVERED\n"
  return out

/-- A callee's ranges by its label. -/
def climOf (l : String) : List (Nat × Nat × Nat) :=
  if (l.splitOn "execute4walk").length > 1 then [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)]
  else if (l.splitOn "Prediction4args").length > 1 then [(0, 1032, 1080)]
  else if (l.splitOn "Prediction3own").length > 1 then [(0, 1032, 1048)]
  else if (l.splitOn "GPow6extend").length > 1 then [(3, 48, 696)]
  else if (l.splitOn "grow_one").length > 1 then [(3, 0, 24)]
  else []

def callReport (A B : Cut2) (S : SState) (l : String) : String := Id.run do
  let clim := climOf l
  -- results: B's registers that are ghosts the leaf does not hold, B's words in the callee's ranges
  let res : List (Reg64 × Nat) := B.regs.filterMap fun (r, e) => match e with
    | .var j => if r == .rax || r == .rdx then some (r, j) else none
    | .ptr rb 0 => if r == .rax then (baseOf B rb).map (r, ·) else none
    | _ => none
  let resM : List (Nat × Nat × Nat) := B.words.filterMap fun w => match w.v with
    | .var j => match rmap [] (res.map (·.2)) A.toCut B.toCut w.r with
      | some r' => if clim.any (fun q => q.1 == r' && decide (q.2.1 ≤ w.off) && decide (w.off < q.2.2))
          then some (r', w.off, j) else none
      | none => none
    | _ => none
  let ex := exOf res resM
  let σ := infer A B S ex clim
  let p := ((List.range B.rs.length).takeWhile fun r => (rmap σ ex A.toCut B.toCut r).isSome).length
  let lim := limOf A S
  let mut out := s!"  CALL σ := [{", ".intercalate (σ.map fun (j, v) => s!"({j}, {cut (ppS v) 300})")}]  res := {reprStr res}  resM := {resM}  p := {p}  lim := {lim}  clim := {clim}\n"
  for q in B.regs do
    if !cregOk2 σ res ex A.toCut B.toCut S q then
      out := out ++ s!"  REG {reprStr q.1}: want {cut (ppS q.2) 200} have {cut ((S.reg q.1).map ppS |>.getD "none") 200}\n"
  if !B.vregs.isEmpty then out := out ++ "  VREGS\n"
  for w in B.words do
    if !cwordOk2 σ res resM A.toCut B.toCut S clim [] p w then
      out := out ++ s!"  WORD r{w.r}+{w.off}:{w.n} want {cut (ppS w.v) 160}\n"
  if !inherits σ ex A.toCut B.toCut p then out := out ++ "  INHERITS\n"
  if !roOk σ ex A.toCut B.toCut p then out := out ++ "  RO\n"
  if !bornOk σ ex A B p then out := out ++ "  BORN\n"
  if !labelsOk σ ex A B then out := out ++ "  LABELS\n"
  if !newDirty B p then out := out ++ "  NEWDIRTY\n"
  if !newRw B p then out := out ++ "  NEWRW\n"
  if !((A.dirty ++ lim ++ clim).all (covered σ ex A B)) then out := out ++ "  COVERED\n"
  return out

def stopStr : Stop → String
  | .at i => s!"at {i}" | .call l i => s!"call {cut l 40} → {i}" | .callAt _ i => s!"callAt → {i}"
  | .stuck i => s!"stuck {i}" | .ret _ => "ret" | .jmpAt _ => "jmpAt" | .out l => s!"out {l}"

/-- The templates by directive. -/
def tmpls : List Cut2 :=
  [chk, aw, am, av, aq, ao, bj, bm, bv, bo, cmp, bc, f1, f2, ta0, ta, hl, hg, hk, hp, fr, fr1, fe, ba, bl,
    bz, bw, dc, d184, dp, dp1, dp2, dp3, e0, e1, e2, e3, e4, h0, h1, h2, h3, h4, ow0, ow, lk, lg, lb, fs,
    fs', fc, fc', fp, fp', rs0, rz, ready, ex, pl, rc, rg, rp]

def tmplAt (i : Nat) : Option Cut2 := tmpls.find? (·.i == i)

def tmplNames : List String :=
  ["chk", "aw", "am", "av", "aq", "ao", "bj", "bm", "bv", "bo", "cmp", "bc", "f1", "f2", "ta0", "ta",
    "hl", "hg", "hk", "hp", "fr", "fr1", "fe", "ba", "bl", "bz", "bw", "dc", "d184", "dp", "dp1", "dp2",
    "dp3", "e0", "e1", "e2", "e3", "e4", "h0", "h1", "h2", "h3", "h4", "ow0", "ow", "lk", "lg", "lb",
    "fs", "fs'", "fc", "fc'", "fp", "fp'", "rs0", "rz", "ready", "ex", "pl", "rc", "rg", "rp"]

def nameAt (i : Nat) : String :=
  match (tmpls.zip tmplNames).find? (·.1.i == i) with
  | some (_, n) => n
  | none => "?"

/-- The writes' ranges: the frame below the pushed registers, a base region or a block whole. -/
def limL (A : Cut2) (S : SState) : List (Nat × Nat × Nat) :=
  let rs := (S.mem.map (·.r)).eraseDups
  rs.map fun r => if r = 0 then (0, 0, 2400) else (r, 0, sizeAt A.toCut r)

def ppLim (l : List (Nat × Nat × Nat)) : String :=
  "[" ++ ", ".intercalate (l.map fun (r, a, b) => s!"({r}, {a}, {b})") ++ "]"

def ppσ (σ : List (Nat × Sym)) : String :=
  "[" ++ ",\n    ".intercalate (σ.map fun (j, v) => s!"({j}, {ppS v})") ++ "]"

def regName (r : Reg64) : String := "." ++ ((reprStr r).splitOn ".").getLast!

/-- The Lean text of a walk's checks. -/
def emit (wn An : String) (A : Cut2) (lv : List Leaf) : String := Id.run do
  let mut states : Array SState := #[]
  for lf in lv do
    unless states.contains lf.S do states := states.push lf.S
  let short := String.ofList (wn.toList.drop 1)
  let mut defs := ""
  let mut conj : List String := []
  let mut bad : List Nat := []
  for (lf, j) in lv.zipIdx do
    let k := (states.idxOf? lf.S).getD 0
    let Sn := s!"{wn}.S{k}"
    let lim := limL A lf.S
    let limB := lim.filter (·.1 < 13)
    match lf.stop with
    | .at i =>
      match tmplAt i with
      | some B =>
        let σ := infer A B lf.S
        let p := pOf σ A B
        let σn := if σ.isEmpty then "[]" else s!"σ{short}{j}"
        unless σ.isEmpty do
          defs := defs ++ s!"/-- `{wn}`'s leaf {j}, at `{nameAt i}`. -/\ndef σ{short}{j} : List (Nat × Sym) :=\n  {ppσ σ}\n\n"
        unless edgeOk2 σ A B p lf.S lim && (A.dirty ++ limB).all (covered σ [] A B) do bad := bad ++ [j]
        conj := conj ++ [s!"edgeOk2 {σn} {An} {nameAt i} {p} {Sn} {ppLim lim} = true ∧\n    ({An}.dirty ++ {ppLim limB}).all (covered {σn} [] {An} {nameAt i}) = true"]
      | none =>
        unless writesWithin lf.S lim && lf.S.reg .rsp == some (.ptr 0 8) do bad := bad ++ [j]
        conj := conj ++ [s!"writesWithin {Sn} {ppLim lim} = true ∧ {Sn}.reg .rsp = some (.ptr 0 8)"]
    | .call l i =>
      match tmplAt i with
      | some B =>
        let clim := climOf l
        let res : List (Reg64 × Nat) := B.regs.filterMap fun (r, e) => match e with
          | .var j => if r == .rax || r == .rdx then some (r, j) else none
          | .ptr rb 0 => if r == .rax then (baseOf B rb).map (r, ·) else none
          | _ => none
        let resM : List (Nat × Nat × Nat) := B.words.filterMap fun w => match w.v with
          | .var j => match rmap [] (res.map (·.2)) A.toCut B.toCut w.r with
            | some r' => if clim.any (fun q => q.1 == r' && decide (q.2.1 ≤ w.off) && decide (w.off < q.2.2))
                then some (r', w.off, j) else none
            | none => none
          | _ => none
        let ex := exOf res resM
        let σ := infer A B lf.S ex clim
        let p := ((List.range B.rs.length).takeWhile fun r => (rmap σ ex A.toCut B.toCut r).isSome).length
        let σn := if σ.isEmpty then "[]" else s!"σ{short}{j}"
        unless σ.isEmpty do
          defs := defs ++ s!"/-- `{wn}`'s leaf {j}, the call's return at `{nameAt i}`. -/\ndef σ{short}{j} : List (Nat × Sym) :=\n  {ppσ σ}\n\n"
        let resS := "[" ++ ", ".intercalate (res.map fun (r, j) => s!"({regName r}, {j})") ++ "]"
        unless callOk2 σ res resM A B p lf.S lim clim [] && (A.dirty ++ limB ++ clim).all (covered σ ex A B) &&
            lf.S.reg .rsp == some (.ptr 0 0) do bad := bad ++ [j]
        conj := conj ++ [s!"callOk2 {σn} {resS} {ppLim resM} {An} {nameAt i} {p} {Sn} {ppLim lim} {ppLim clim} [] = true ∧\n    ({An}.dirty ++ {ppLim limB} ++ {ppLim clim}).all\n      (covered {σn} (exOf {resS} {ppLim resM}) {An} {nameAt i}) = true ∧\n    {Sn}.reg .rsp = some (.ptr 0 0)"]
      | none => pure ()
    | _ => pure ()
  if conj.isEmpty then return defs
  let flag := if bad.isEmpty then "" else s!"-- FAIL leaves {bad}\n"
  return flag ++ defs ++ s!"/-- `{wn}`'s leaves at the next cuts. -/\ntheorem ok_{short} :\n    " ++ " ∧\n    ".intercalate conj ++ " := by\n  decide +kernel\n"


def walkReport (name : String) (A : Cut2) (lv : List Leaf) : String := Id.run do
  let mut out := s!"== {name} ({A.i})\n"
  for (lf, j) in lv.zipIdx do
    out := out ++ s!" [{j}] {stopStr lf.stop}\n"
    match lf.stop with
    | .at i =>
      match tmplAt i with
      | some B => out := out ++ report A B lf.S
      | none => out := out ++ "  (no template)\n"
    | .call l i =>
      match tmplAt i with
      | some B => out := out ++ callReport A B lf.S l
      | none => out := out ++ "  (no template)\n"
    | .callAt t i =>
      match tmplAt i with
      | some B => out := out ++ s!"  callAt {cut (ppS t) 80}\n" ++ callReport A B lf.S ""
      | none => out := out ++ "  (no template)\n"
    | _ => pure ()
  return out

end

open ProverX64V3Clmul.Execute.SegmentsRun ProverX64V3Clmul.Execute.SegRun.Top.Serial

#eval IO.println (emit "wChk" "chk" chk ((run code jt stops chk.i chk.S).getD []))
#eval IO.println (emit "wAw" "aw" aw ((run code jt stops aw.i aw.S).getD []))
#eval IO.println (emit "wAm" "am" am ((run code jt stops am.i am.S).getD []))
#eval IO.println (emit "wAv" "av" av ((run code jt stops av.i av.S).getD []))
#eval IO.println (emit "wAq" "aq" aq ((run code jt stops aq.i aq.S).getD []))
#eval IO.println (emit "wAo" "ao" ao ((run code jt stops ao.i ao.S).getD []))
#eval IO.println (emit "wBj" "bj" bj ((run code jt stops bj.i bj.S).getD []))
#eval IO.println (emit "wBm" "bm" bm ((run code jt stops bm.i bm.S).getD []))
#eval IO.println (emit "wBv" "bv" bv ((run code jt stops bv.i bv.S).getD []))
#eval IO.println (emit "wBo" "bo" bo ((run code jt stops bo.i bo.S).getD []))
#eval IO.println (emit "wCmp" "cmp" cmp ((run code jt stops cmp.i cmp.S).getD []))
#eval IO.println (emit "wBc" "bc" bc ((run code jt stops bc.i bc.S).getD []))
#eval IO.println (emit "wF1" "f1" f1 ((run code jt stops f1.i f1.S).getD []))
#eval IO.println (emit "wF2" "f2" f2 ((run code jt stops f2.i f2.S).getD []))
#eval IO.println (emit "wTa0" "ta0" ta0 ((run code jt stops ta0.i ta0.S).getD []))
#eval IO.println (emit "wTa" "ta" ta ((run code jt stops ta.i ta.S).getD []))
#eval IO.println (emit "wHl" "hl" hl ((run code jt stops hl.i hl.S).getD []))
#eval IO.println (emit "wFr" "fr" fr ((run code jt stops fr.i fr.S).getD []))
#eval IO.println (emit "wFr1" "fr1" fr1 ((run code jt stops fr1.i fr1.S).getD []))
#eval IO.println (emit "wFe" "fe" fe ((run code jt stops fe.i fe.S).getD []))
#eval IO.println (emit "wHg" "hg" hg ((run code jt stops hg.i hg.S).getD []))
#eval IO.println (emit "wHk" "hk" hk ((run code jt stops hk.i hk.S).getD []))
#eval IO.println (emit "wHp" "hp" hp ((run code jt stops hp.i hp.S).getD []))
#eval IO.println (emit "wDc" "dc" dc ((run code jt stops dc.i dc.S).getD []))
#eval IO.println (emit "wD184" "d184" d184 ((run code jt stops d184.i d184.S).getD []))
#eval IO.println (emit "wDp" "dp" dp ((run code jt stops dp.i dp.S).getD []))
#eval IO.println (emit "wDp1" "dp1" dp1 ((run code jt stops dp1.i dp1.S).getD []))
#eval IO.println (emit "wDp2" "dp2" dp2 ((run code jt stops dp2.i dp2.S).getD []))
#eval IO.println (emit "wDp3" "dp3" dp3 ((run code jt stops dp3.i dp3.S).getD []))
#eval IO.println (emit "wE0" "e0" e0 ((run code jt stops e0.i e0.S).getD []))
#eval IO.println (emit "wE1" "e1" e1 ((run code jt stops e1.i e1.S).getD []))
#eval IO.println (emit "wE2" "e2" e2 ((run code jt stops e2.i e2.S).getD []))
#eval IO.println (emit "wE3" "e3" e3 ((run code jt stops e3.i e3.S).getD []))
#eval IO.println (emit "wE4" "e4" e4 ((run code jt stops e4.i e4.S).getD []))
#eval IO.println (emit "wH0" "h0" h0 ((run code jt stops h0.i h0.S).getD []))
#eval IO.println (emit "wH1" "h1" h1 ((run code jt stops h1.i h1.S).getD []))
#eval IO.println (emit "wH2" "h2" h2 ((run code jt stops h2.i h2.S).getD []))
#eval IO.println (emit "wH3" "h3" h3 ((run code jt stops h3.i h3.S).getD []))
#eval IO.println (emit "wH4" "h4" h4 ((run code jt stops h4.i h4.S).getD []))
#eval IO.println (emit "wBa" "ba" ba ((run code jt stops ba.i ba.S).getD []))
#eval IO.println (emit "wBl" "bl" bl ((run code jt stops bl.i bl.S).getD []))
#eval IO.println (emit "wBz" "bz" bz ((run code jt stops bz.i bz.S).getD []))
#eval IO.println (emit "wBw" "bw" bw ((run code jt stops bw.i bw.S).getD []))
#eval IO.println (emit "wOw0" "ow0" ow0 ((run code jt stops2 ow0.i ow0.S).getD []))
#eval IO.println (emit "wOw" "ow" ow ((run code jt stops2 ow.i ow.S).getD []))
#eval IO.println (emit "wLk" "lk" lk ((run code jt stops2 lk.i lk.S).getD []))
#eval IO.println (emit "wLg" "lg" lg ((run code jt stops2 lg.i lg.S).getD []))
#eval IO.println (emit "wLb" "lb" lb ((run code jt stops2 lb.i lb.S).getD []))
#eval IO.println (emit "wFs" "fs" fs ((run code jt stops2 fs.i fs.S).getD []))
#eval IO.println (emit "wFs'" "fs'" fs' ((run code jt stops2 fs'.i fs'.S).getD []))
#eval IO.println (emit "wFc" "fc" fc ((run code jt stops2 fc.i fc.S).getD []))
#eval IO.println (emit "wFc'" "fc'" fc' ((run code jt stops2 fc'.i fc'.S).getD []))
#eval IO.println (emit "wFp" "fp" fp ((run code jt stops2 fp.i fp.S).getD []))
#eval IO.println (emit "wFp'" "fp'" fp' ((run code jt stops2 fp'.i fp'.S).getD []))
#eval IO.println (emit "wRs0" "rs0" rs0 ((run code jt stops2 rs0.i rs0.S).getD []))
#eval IO.println (emit "wRz" "rz" rz ((run code jt stops2 rz.i rz.S).getD []))
#eval IO.println (emit "wEx" "ex" ex ((run code jt stops2 ex.i ex.S).getD []))
#eval IO.println (emit "wPl" "pl" pl ((run code jt stops2 pl.i pl.S).getD []))
#eval IO.println (emit "wRc" "rc" rc ((run code jt stops2 rc.i rc.S).getD []))
#eval IO.println (emit "wRg" "rg" rg ((run code jt stops2 rg.i rg.S).getD []))
#eval IO.println (emit "wRp" "rp" rp ((run code jt stops2 rp.i rp.S).getD []))
#eval IO.println (emit "wBl32" "bl" bl ((run code jt stopsD 1634 (afterDiv 283 284 wBl.S0)).getD []))
#eval IO.println (emit "wBl64" "bl" bl ((run code jt stopsD 1629 (afterDiv 283 284 wBl.S1)).getD []))
#eval IO.println (emit "wBz32" "bz" bz ((run code jt stopsD 1681 (afterDiv 283 284 wBz.S0)).getD []))
#eval IO.println (emit "wBz64" "bz" bz ((run code jt stopsD 1674 (afterDiv 283 284 wBz.S0)).getD []))
#eval IO.println (emit "wBzE32" "bz" bz ((run code jt stopsD 1703 (afterDiv 285 286 wBz.S1)).getD []))
#eval IO.println (emit "wBzE64" "bz" bz ((run code jt stopsD 1697 (afterDiv 285 286 wBz.S2)).getD []))
#eval IO.println (emit "wBz32a" "bz" bz ((run code jt stopsD 1703 (afterDiv 285 286 wBz32.S0)).getD []))
#eval IO.println (emit "wBz64a" "bz" bz ((run code jt stopsD 1703 (afterDiv 285 286 wBz64.S0)).getD []))
#eval IO.println (emit "wBz32b" "bz" bz ((run code jt stopsD 1697 (afterDiv 285 286 wBz32.S1)).getD []))
#eval IO.println (emit "wBl32a" "bl" bl ((run code jt stopsD 1614 (afterDiv 285 286 wBl32.S0)).getD []))
#eval IO.println (emit "wBl32b" "bl" bl ((run code jt stopsD 1644 (afterDiv 285 286 wBl32.S0)).getD []))
#eval IO.println (emit "wBl64a" "bl" bl ((run code jt stopsD 1614 (afterDiv 285 286 wBl64.S0)).getD []))
#eval IO.println (emit "wBl64b" "bl" bl ((run code jt stopsD 1644 (afterDiv 285 286 wBl64.S0)).getD []))

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Explore
