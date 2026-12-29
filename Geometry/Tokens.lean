import Geometry.Tile
namespace Duplex
/-! Ten exact integer checks, each a computation in the Lean kernel. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
def cell0 : Cell := ⟨240722500000,240497500000,112500000,1000000⟩
def digits0 : List Bool := [true,true,true,false,false,false]
theorem witness0 : certified cell0 digits0 = true := by decide +kernel

def cell1 : Cell := ⟨240910000000,240310000000,75000000,1000000⟩
def digits1 : List Bool := [false,false,true,false,true,true,true]
theorem witness1 : certified cell1 digits1 = true := by decide +kernel

def cell2 : Cell := ⟨241022500000,240197500000,37500000,1000000⟩
def digits2 : List Bool := [false,false,true,true]
theorem witness2 : certified cell2 digits2 = true := by decide +kernel

def cell3 : Cell := ⟨241097500000,240122500000,37500000,1000000⟩
def digits3 : List Bool := [false,false,true,true]
theorem witness3 : certified cell3 digits3 = true := by decide +kernel

def cell4 : Cell := ⟨241210000000,240010000000,75000000,1000000⟩
def digits4 : List Bool := [false,false,true,true,false,true,true]
theorem witness4 : certified cell4 digits4 = true := by decide +kernel

def cell5 : Cell := ⟨240952500000,240277500000,337500000,4000000⟩
def digits5 : List Bool := [true]
theorem witness5 : certified cell5 digits5 = true := by decide +kernel

def cell6 : Cell := ⟨241397500000,239822500000,112500000,1000000⟩
def digits6 : List Bool := [false,false,true,true,true]
theorem witness6 : certified cell6 digits6 = true := by decide +kernel

def cell7 : Cell := ⟨241585000000,239635000000,75000000,1000000⟩
def digits7 : List Bool := [true,true,true,true,false,false,false]
theorem witness7 : certified cell7 digits7 = true := by decide +kernel

def cell8 : Cell := ⟨241735000000,239485000000,75000000,1000000⟩
def digits8 : List Bool := [false,true,false,true,true]
theorem witness8 : certified cell8 digits8 = true := by decide +kernel

def cell9 : Cell := ⟨241552500000,239677500000,262500000,4000000⟩
def digits9 : List Bool := [true]
theorem witness9 : certified cell9 digits9 = true := by decide +kernel

#print axioms witness1
end Duplex
